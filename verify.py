"""Verify the cover, witness and (optionally) every leaf proof of the release.

Default run: core audit, archived root cover, and the bundled proofs/c001.lrat.gz.
--proofs DIR: check all leaf proofs from fssp5-proofs-*.zip packs and/or loose files.
--case ID|all: regenerate leaves with an external CaDiCaL and re-check them.

All LRAT proofs are checked with the formally verified cake_lpr checker.
"""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import platform
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile
import zlib

from semantics import audit, TABLE, KEYS, STATES, WORK

ROOT = Path(__file__).resolve().parent
VENDOR = 'vendor/cake_lpr'
CHECKER_FLAGS = ['--CML_HEAP_SIZE=1400', '--CML_STACK_SIZE=128']
EXPECTED_STDOUT = b's VERIFIED UNSAT'
LEAF_COUNT = 123
PROOF_NAME = re.compile(r'c[0-9]{3}\.lrat\.gz')
PACK_GLOB = 'fssp5-proofs-*.zip'
SHA256_HEX = re.compile(r'[0-9a-f]{64}')
CERT_FIELDS = {'id', 'cnf_sha256', 'lrat_sha256', 'gzip_sha256', 'lrat_bytes', 'gzip_bytes'}
CHUNK = 1 << 20


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha256_hex(data):
    return hashlib.sha256(data).hexdigest()


def opposite(clause):
    return [-x for x in clause]


# ---------------------------------------------------------------- formulas

def read_base(spec, root=ROOT):
    """Return (clause body bytes, clause list) of full.cnf.gz or sparse.cnf.gz."""
    raw = gzip.decompress((root / (spec + '.cnf.gz')).read_bytes())
    head, body = raw.split(b'\n', 1)
    clauses = []
    for line in body.splitlines():
        vs = tuple(map(int, line.split()))
        require(vs[-1] == 0 and all(1 <= abs(v) <= 2556 for v in vs[:-1]), 'invalid clause')
        clauses.append(vs[:-1])
    require(head == f'p cnf 2556 {len(clauses)}'.encode(), 'DIMACS header')
    return body, clauses


def dimacs(nvars, clauses):
    return (f'p cnf {nvars} {len(clauses)}\n' +
            ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses)).encode()


def check_witness(path):
    """Check the transition table witness and simulate lines of length 2..12."""
    table = {}
    for line in Path(path).read_text().splitlines():
        row = line.split('#', 1)[0].split()
        if row and row[0] != 'k':
            require(len(row) == 4, 'invalid witness entry')
            l, c, r, out = row
            require((l, c, r) not in table and out in tuple(STATES), 'invalid witness entry')
            table[l, c, r] = out
    require(set(table) == set(KEYS), 'witness domain')
    require(table['L', 'L', 'L'] == table['L', 'L', '*'] == 'L', 'quiescence')
    for (l, c, r), v in table.items():
        if '*' not in (l, r):
            require(table[r, c, l] == v, 'interior reflection')
            if c == 'G' and (l, r) != ('G', 'G'):
                require(v == 'G', 'weak B1')
    for n in range(2, 13):
        row = 'G' + 'L' * (n - 1)
        for tick in range(1, 2 * n - 1):
            wall = '*' + row + '*'
            row = ''.join(table[tuple(wall[i:i + 3])] for i in range(n))
            require('F' not in row if tick < 2 * n - 2 else row == 'F' * n,
                    f'witness length {n}, tick {tick}')


def swap_map():
    """Return the A<->B variable involution as a literal map."""
    name = str.maketrans('AB', 'BA')
    p = {}
    for key in KEYS:
        other = tuple(x.translate(name) for x in key)
        for d, v in TABLE[key].items():
            p[v] = TABLE[other][d.translate(name)]
    for start in range(481, 2557, 4):
        for i, s in enumerate(WORK):
            p[start + i] = start + WORK.index(s.translate(name))
    require(len(p) == 2556 and all(p[p[v]] == v for v in p), 'involution')
    return lambda v: p[v] if v > 0 else -p[-v]


def histogram(clauses):
    return Counter(tuple(sorted(c)) for c in clauses)


# ---------------------------------------------------------------- certificates

def load_certificates(path, manifest):
    """Load certificates.json and match it one-to-one to the manifest leaves."""
    try:
        certs = json.loads(Path(path).read_text())
    except (OSError, ValueError) as err:
        raise ValueError(f'cannot read certificates: {err}')
    require(isinstance(certs, list) and len(certs) == LEAF_COUNT,
            f'certificates must be a list of {LEAF_COUNT} entries')
    by_id = {}
    for cert in certs:
        require(isinstance(cert, dict) and set(cert) == CERT_FIELDS, 'certificate fields')
        for key in ('cnf_sha256', 'lrat_sha256', 'gzip_sha256'):
            require(isinstance(cert[key], str) and SHA256_HEX.fullmatch(cert[key]),
                    f'bad {key} for {cert["id"]}')
        for key in ('lrat_bytes', 'gzip_bytes'):
            require(type(cert[key]) is int and cert[key] > 0, f'bad {key} for {cert["id"]}')
        require(cert['id'] not in by_id, f'duplicate certificate {cert["id"]}')
        by_id[cert['id']] = cert
    leaves = {r['id']: r for r in manifest if 'base_clause' not in r}
    require(set(by_id) == set(leaves), 'certificates do not match manifest leaves')
    for cid, cert in by_id.items():
        require(cert['cnf_sha256'] == leaves[cid]['cnf_sha256'], f'CNF hash mismatch {cid}')
    return by_id


class ProofStore:
    """Locate archived gzip proofs by ID without extracting anything to disk."""

    def __init__(self, directory=None, files=None):
        self.locations = {}   # id -> ('file', Path) or ('zip', Path, member name)
        if files:
            for cid, path in files.items():
                self.locations[cid] = ('file', Path(path))
        if directory is not None:
            self._scan(Path(directory))

    def _add(self, cid, location):
        require(cid not in self.locations, f'duplicate proof for {cid}')
        self.locations[cid] = location

    def _scan(self, directory):
        require(directory.is_dir(), f'not a directory: {directory}')
        for path in sorted(directory.iterdir()):
            if PROOF_NAME.fullmatch(path.name) and path.is_file():
                self._add(path.name[:4], ('file', path))
            elif path.is_file() and path.match(PACK_GLOB):
                self._scan_pack(path)

    def _scan_pack(self, pack):
        try:
            with zipfile.ZipFile(pack) as zf:
                for info in zf.infolist():
                    require(PROOF_NAME.fullmatch(info.filename), f'unexpected member in {pack.name}')
                    require(info.compress_type == zipfile.ZIP_STORED, f'member not stored: {info.filename}')
                    self._add(info.filename[:4], ('zip', pack, info.filename))
        except zipfile.BadZipFile as err:
            raise ValueError(f'bad proof pack {pack.name}: {err}')

    def read(self, cid, limit):
        """Return the gzip bytes of one proof, refusing anything larger than limit."""
        require(cid in self.locations, f'missing proof {cid}')
        loc = self.locations[cid]
        try:
            if loc[0] == 'file':
                with loc[1].open('rb') as f:
                    data = f.read(limit + 1)
            else:
                with zipfile.ZipFile(loc[1]) as zf, zf.open(loc[2]) as f:
                    data = f.read(limit + 1)
        except (OSError, zipfile.BadZipFile) as err:
            raise ValueError(f'cannot read proof {cid}: {err}')
        return data


def unpack_proof(cert, gz_data, dest):
    """Validate gzip bytes against a certificate and write the LRAT to dest."""
    cid = cert['id']
    require(len(gz_data) == cert['gzip_bytes'], f'gzip size mismatch {cid}')
    require(sha256_hex(gz_data) == cert['gzip_sha256'], f'gzip hash mismatch {cid}')
    dec = zlib.decompressobj(wbits=31)
    digest = hashlib.sha256()
    total = 0
    try:
        with dest.open('wb') as out:
            for start in range(0, len(gz_data), CHUNK):
                piece = dec.decompress(gz_data[start:start + CHUNK], cert['lrat_bytes'] + 1 - total)
                total += len(piece)
                require(total <= cert['lrat_bytes'] and not dec.unconsumed_tail, f'LRAT too large {cid}')
                digest.update(piece)
                out.write(piece)
            require(dec.eof and not dec.unused_data, f'bad gzip stream {cid}')
    except zlib.error as err:
        raise ValueError(f'bad gzip stream {cid}: {err}')
    require(total == cert['lrat_bytes'], f'LRAT size mismatch {cid}')
    require(digest.hexdigest() == cert['lrat_sha256'], f'LRAT hash mismatch {cid}')


# ---------------------------------------------------------------- checker

def build_checker(tmp, root=ROOT):
    """Compile the vendored cake_lpr after checking its inputs against the release hashes."""
    vendor = root / VENDOR
    sums = {}
    for line in (vendor / 'cake_lpr.sha256').read_text().splitlines():
        digest, name = line.split()
        sums[name] = digest
    machine = platform.machine().lower()
    if machine in ('x86_64', 'amd64'):
        asm = 'cake_lpr.S'
    elif machine in ('arm64', 'aarch64'):
        asm = 'cake_lpr_arm8.S'
    else:
        raise ValueError(f'unsupported architecture {machine}')
    srcdir = tmp / 'cake_src'
    srcdir.mkdir()
    for name in ('basis_ffi.c', asm):
        data = (vendor / name).read_bytes()
        require(name in sums and sha256_hex(data) == sums[name], f'vendored {name} hash mismatch')
        (srcdir / name).write_bytes(data)   # compile exactly the bytes that were hashed
    exe = tmp / 'cake_lpr'
    subprocess.run(['cc', '-O2', srcdir / 'basis_ffi.c', srcdir / asm, '-o', exe],
                   check=True, capture_output=True)
    return exe


def check_proof(checker, cnf, proof):
    """Run cake_lpr; demand exit status 0 and exactly 's VERIFIED UNSAT' on stdout."""
    run = subprocess.run([str(checker), *CHECKER_FLAGS, str(cnf), str(proof)], capture_output=True)
    require(run.returncode == 0 and run.stdout.strip() == EXPECTED_STDOUT,
            f'proof check failed for {Path(proof).name}: exit {run.returncode}, '
            f'stdout {run.stdout[:80]!r}, stderr {run.stderr[:200]!r}')


# ---------------------------------------------------------------- main flow

def verify_core(root=ROOT):
    """Run all semantic checks; return (manifest, leaf CNF bytes by ID, cover CNF bytes)."""
    manifest = json.loads((root / 'manifest.json').read_text())
    bases = {s: read_base(s, root) for s in ('full', 'sparse')}
    full = bases['full'][1]
    require(len(full) == 144709, 'formula size')
    audit(full)
    require(not (Counter(bases['sparse'][1]) - Counter(full)), 'sparse formula is not a subformula')
    check_witness(root / 'witness.txt')
    perm = swap_map()
    require(histogram(full) == histogram([perm(x) for x in c] for c in full), 'formula automorphism')
    original = set(full)
    top = [list(TABLE[tuple('GLL')].values())]
    require(tuple(top[0]) in original, 'missing GLL input clause')
    leaves = {}
    for rec in manifest:
        cube = rec['units']
        clause = opposite(cube)
        if 'base_clause' in rec:
            require(clause == rec['base_clause'] and tuple(clause) in original, 'base clause mismatch')
        else:
            body, cs = bases[rec['spec']]
            n = len(cs) + len(cube)
            head = f'p cnf 2556 {n}\n'.encode()
            units = b''.join(f'{v} 0\n'.encode() for v in cube)
            digest = hashlib.sha256(head)
            digest.update(body)
            digest.update(units)
            require(digest.hexdigest() == rec['cnf_sha256'], f"leaf formula mismatch {rec['id']}")
            require(rec['checker'].startswith(f'VERIFIED: empty clause derived; original_clauses={n} '),
                    'receipt')
            leaves[rec['id']] = head + body + units
        top.extend((clause, [perm(v) for v in clause]))
    cover = dimacs(480, top)
    require(cover == (root / 'cover.cnf').read_bytes(), 'cover CNF mismatch')
    return manifest, leaves, cover


def check_archived(checker, certs, store, ids, leaves, tmp, log=print):
    """Check archived proofs for the given leaf IDs, streaming one at a time."""
    cnf, proof = tmp / 'leaf.cnf', tmp / 'leaf.lrat'
    for cid in ids:
        cert = certs[cid]
        cnf.write_bytes(leaves[cid])
        require(sha256_hex(leaves[cid]) == cert['cnf_sha256'], f'CNF hash mismatch {cid}')
        unpack_proof(cert, store.read(cid, cert['gzip_bytes']), proof)
        check_proof(checker, cnf, proof)
        proof.unlink()
        log(cid, 'archived proof verified.')


def regenerate(checker, cadical, ids, leaves, tmp, log=print):
    """Re-solve leaves with CaDiCaL (binary LRAT) and check the fresh proofs."""
    cnf, proof = tmp / 'leaf.cnf', tmp / 'leaf.lrat'
    for cid in ids:
        cnf.write_bytes(leaves[cid])
        result = subprocess.run([cadical, '-q', '--lrat', '--binary=true', str(cnf), str(proof)],
                                stdout=subprocess.DEVNULL)
        require(result.returncode == 20, f'leaf solver did not return UNSAT for {cid}')
        check_proof(checker, cnf, proof)
        proof.unlink()
        log(cid, 'regenerated proof verified.')


def run(args, root=ROOT, log=print):
    manifest, leaves, cover = verify_core(root)
    log('Witness 2..12, direct semantics, SAT input hashes, A/B automorphism and cover CNF passed.')
    require(not args.case or args.case == 'all' or args.case in leaves, 'unknown case')
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        if args.checker:
            checker = args.checker.resolve()
            require(checker.is_file(), f'checker not found: {checker}')
        else:
            checker = build_checker(tmp, root)
        check_proof(checker, root / 'cover.cnf', root / 'cover.lrat')
        log('Archived root cover proof passed.')
        if args.case:
            ids = sorted(leaves) if args.case == 'all' else [args.case]
            regenerate(checker, args.cadical, ids, leaves, tmp, log)
            return
        certs = load_certificates(root / 'certificates.json', manifest)
        if args.proofs:
            store = ProofStore(directory=args.proofs)
            require(set(store.locations) == set(certs), 'proof set does not match certificates')
            ids = sorted(certs)
            require(len(ids) == LEAF_COUNT, 'nonempty cases skipped')
        else:
            store = ProofStore(files={'c001': root / 'proofs' / 'c001.lrat.gz'})
            ids = ['c001']
        check_archived(checker, certs, store, ids, leaves, tmp, log)
        log(f'{len(ids)} of {LEAF_COUNT} leaf proofs verified.')


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--proofs', type=Path,
                        help='directory with fssp5-proofs-*.zip packs or cNNN.lrat.gz files; checks all leaves')
    parser.add_argument('--case', help='regenerate and verify one leaf by ID, or all leaves with "all" '
                                       '(not combinable with --proofs)')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for --case')
    parser.add_argument('--checker', type=Path,
                        help='prebuilt cake_lpr; default compiles the vendored source')
    args = parser.parse_args(argv)
    if args.proofs and args.case:
        parser.error('--proofs and --case are mutually exclusive')
    return args


def main(argv=None):
    args = parse_args(argv)
    if not __debug__:
        raise RuntimeError('run Python without -O')
    run(args)


if __name__ == '__main__':
    main()
