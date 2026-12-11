"""Unit tests and negative controls for verify.py (no network, fake checkers only)."""
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import stat
import tempfile
import unittest
from unittest import mock
import zipfile

import verify

ROOT = Path(__file__).resolve().parent
OK_LINE = 's VERIFIED UNSAT'


def write_script(path, body):
    path.write_text('#!/bin/sh\n' + body + '\n')
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


def fake_checker(directory, stdout=OK_LINE, exit_code=0, log=None):
    """A stand-in checker that insists on the required flags and optionally logs calls."""
    lines = ['[ "$1" = --CML_HEAP_SIZE=1400 ] && [ "$2" = --CML_STACK_SIZE=128 ] || exit 3']
    if log:
        lines.append(f'echo "$3" >> "{log}"')
    lines += [f"printf '%s\\n' '{stdout}'", f'exit {exit_code}']
    return write_script(directory / 'fake_checker', '\n'.join(lines))


def sha(data):
    return hashlib.sha256(data).hexdigest()


class TempDirCase(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.tmp = Path(self._tmp.name)


class CheckProofTests(TempDirCase):
    def run_with(self, **kw):
        checker = fake_checker(self.tmp, **kw)
        verify.check_proof(checker, self.tmp / 'a.cnf', self.tmp / 'a.lrat')

    def test_accepts_exact_output(self):
        self.run_with()

    def test_rejects_other_stdout(self):
        for text in ('s VERIFIED', 's NOT VERIFIED UNSAT', 'c note; s VERIFIED UNSAT', ''):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.run_with(stdout=text)

    def test_rejects_nonzero_exit_even_with_good_output(self):
        with self.assertRaises(ValueError):
            self.run_with(exit_code=1)

    def test_old_prototype_receipt_is_not_accepted(self):
        with self.assertRaises(ValueError):
            self.run_with(stdout='VERIFIED: empty clause derived; original_clauses=1')


class UnpackProofTests(TempDirCase):
    def make(self, payload=b'lrat payload' * 50):
        gz = gzip.compress(payload, mtime=0)
        cert = {'id': 'c001', 'gzip_sha256': sha(gz), 'gzip_bytes': len(gz),
                'lrat_sha256': sha(payload), 'lrat_bytes': len(payload)}
        return cert, gz, payload

    def test_roundtrip(self):
        cert, gz, payload = self.make()
        verify.unpack_proof(cert, gz, self.tmp / 'out')
        self.assertEqual((self.tmp / 'out').read_bytes(), payload)

    def test_rejections(self):
        cert, gz, _ = self.make()
        corrupted = bytes([gz[0] ^ 1]) + gz[1:]
        cases = {
            'gzip hash': (cert, corrupted),
            'gzip size': (dict(cert, gzip_bytes=cert['gzip_bytes'] + 1), gz),
            'lrat hash': (dict(cert, lrat_sha256='0' * 64), gz),
            'lrat size too small': (dict(cert, lrat_bytes=cert['lrat_bytes'] - 1), gz),
            'lrat size too big': (dict(cert, lrat_bytes=cert['lrat_bytes'] + 1), gz),
        }
        trailing = gz + b'junk'
        cases['trailing data'] = (dict(cert, gzip_sha256=sha(trailing), gzip_bytes=len(trailing)), trailing)
        truncated = gz[:-6]
        cases['truncated'] = (dict(cert, gzip_sha256=sha(truncated), gzip_bytes=len(truncated)), truncated)
        for name, (c, data) in cases.items():
            with self.subTest(name), self.assertRaises(ValueError):
                verify.unpack_proof(c, data, self.tmp / 'out')


class ProofStoreTests(TempDirCase):
    def write_zip(self, name, members, compression=zipfile.ZIP_STORED):
        with zipfile.ZipFile(self.tmp / name, 'w', compression) as zf:
            for member, data in members:
                zf.writestr(member, data)

    def test_reads_zip_and_loose_files(self):
        self.write_zip('fssp5-proofs-1.zip', [('c001.lrat.gz', b'one')])
        (self.tmp / 'c002.lrat.gz').write_bytes(b'two')
        store = verify.ProofStore(directory=self.tmp)
        self.assertEqual(set(store.locations), {'c001', 'c002'})
        self.assertEqual(store.read('c001', 100), b'one')
        self.assertEqual(store.read('c002', 100), b'two')

    def test_read_is_bounded(self):
        (self.tmp / 'c002.lrat.gz').write_bytes(b'x' * 100)
        store = verify.ProofStore(directory=self.tmp)
        self.assertEqual(len(store.read('c002', 10)), 11)

    def test_rejects_duplicates_across_zip_and_file(self):
        self.write_zip('fssp5-proofs-1.zip', [('c001.lrat.gz', b'one')])
        (self.tmp / 'c001.lrat.gz').write_bytes(b'again')
        with self.assertRaises(ValueError):
            verify.ProofStore(directory=self.tmp)

    def test_rejects_duplicates_across_packs(self):
        self.write_zip('fssp5-proofs-1.zip', [('c001.lrat.gz', b'one')])
        self.write_zip('fssp5-proofs-2.zip', [('c001.lrat.gz', b'one')])
        with self.assertRaises(ValueError):
            verify.ProofStore(directory=self.tmp)

    def test_rejects_arbitrary_member_names(self):
        for bad in ('../c001.lrat.gz', 'sub/c001.lrat.gz', '/abs/c001.lrat.gz', 'c001.lrat', 'evil.txt'):
            with self.subTest(bad=bad):
                self.write_zip('fssp5-proofs-1.zip', [(bad, b'x')])
                with self.assertRaises(ValueError):
                    verify.ProofStore(directory=self.tmp)

    def test_rejects_compressed_members(self):
        self.write_zip('fssp5-proofs-1.zip', [('c001.lrat.gz', b'a' * 1000)], zipfile.ZIP_DEFLATED)
        with self.assertRaises(ValueError):
            verify.ProofStore(directory=self.tmp)

    def test_rejects_corrupt_pack(self):
        (self.tmp / 'fssp5-proofs-1.zip').write_bytes(b'not a zip')
        with self.assertRaises(ValueError):
            verify.ProofStore(directory=self.tmp)

    def test_missing_proof(self):
        store = verify.ProofStore(directory=self.tmp)
        with self.assertRaises(ValueError):
            store.read('c001', 10)

    def test_ignores_unrelated_files(self):
        (self.tmp / 'notes.txt').write_text('hi')
        self.assertEqual(verify.ProofStore(directory=self.tmp).locations, {})


class CertificateTests(TempDirCase):
    def setUp(self):
        super().setUp()
        self.manifest = [{'id': 'c000', 'units': [-1], 'base_clause': [1]}]
        self.manifest += [{'id': f'c{i:03d}', 'units': [i], 'cnf_sha256': sha(str(i).encode())}
                          for i in range(1, verify.LEAF_COUNT + 1)]
        self.certs = [{'id': r['id'], 'cnf_sha256': r['cnf_sha256'], 'lrat_sha256': '1' * 64,
                       'gzip_sha256': '2' * 64, 'lrat_bytes': 10, 'gzip_bytes': 5}
                      for r in self.manifest[1:]]

    def load(self, certs):
        path = self.tmp / 'certificates.json'
        path.write_text(json.dumps(certs))
        return verify.load_certificates(path, self.manifest)

    def test_valid(self):
        self.assertEqual(len(self.load(self.certs)), verify.LEAF_COUNT)

    def test_missing_file(self):
        with self.assertRaises(ValueError):
            verify.load_certificates(self.tmp / 'nope.json', self.manifest)

    def test_rejections(self):
        def with_change(index, **changes):
            certs = [dict(c) for c in self.certs]
            certs[index].update(changes)
            return certs
        cases = {
            'missing entry': self.certs[:-1],
            'duplicate id': with_change(1, id='c001'),
            'unknown id': with_change(1, id='c999'),
            'wrong cnf hash': with_change(5, cnf_sha256='3' * 64),
            'bad hex': with_change(5, lrat_sha256='xyz'),
            'bad size type': with_change(5, gzip_bytes='5'),
            'zero size': with_change(5, lrat_bytes=0),
            'extra field': with_change(5, extra=1),
            'not a list': {'a': 1},
        }
        for name, certs in cases.items():
            with self.subTest(name), self.assertRaises(ValueError):
                self.load(certs)


class WitnessTests(TempDirCase):
    def mutated(self, edit):
        out = []
        for line in (ROOT / 'witness.txt').read_text().splitlines():
            row = line.split('#', 1)[0].split()
            out.append(edit(row, line) if len(row) == 4 else line)
        path = self.tmp / 'witness.txt'
        path.write_text('\n'.join(out) + '\n')
        return path

    def test_release_witness_passes(self):
        verify.check_witness(ROOT / 'witness.txt')

    def test_wrong_quiescence_output(self):
        path = self.mutated(lambda r, line: 'L L L G' if r[:3] == ['L', 'L', 'L'] else line)
        with self.assertRaises(ValueError):
            verify.check_witness(path)

    def test_missing_entry(self):
        path = self.mutated(lambda r, line: '' if r[:3] == ['G', 'L', 'L'] else line)
        with self.assertRaises(ValueError):
            verify.check_witness(path)

    def test_duplicate_entry(self):
        path = self.tmp / 'witness.txt'
        text = (ROOT / 'witness.txt').read_text()
        path.write_text(text + 'L L L L\n')
        with self.assertRaises(ValueError):
            verify.check_witness(path)

    def test_unknown_state(self):
        path = self.mutated(lambda r, line: 'G L L Z' if r[:3] == ['G', 'L', 'L'] else line)
        with self.assertRaises(ValueError):
            verify.check_witness(path)


class SemanticsTests(unittest.TestCase):
    def test_unjustified_clause_is_rejected(self):
        _, clauses = verify.read_base('full')
        verify.audit(clauses)
        with self.assertRaises(ValueError):
            verify.audit(clauses + [(1, 2, 3)])

    def test_swap_map_is_involution(self):
        perm = verify.swap_map()
        for v in (1, 17, 480, 481, 2556):
            self.assertEqual(perm(perm(v)), v)
            self.assertEqual(perm(-v), -perm(v))


class BuildCheckerTests(TempDirCase):
    def test_tampered_vendored_source_is_rejected_before_compiling(self):
        vendor = self.tmp / 'root' / verify.VENDOR
        shutil.copytree(ROOT / verify.VENDOR, vendor)
        with (vendor / 'basis_ffi.c').open('ab') as f:
            f.write(b'\n/* tampered */\n')
        with self.assertRaises(ValueError):
            verify.build_checker(self.tmp, self.tmp / 'root')


class EndToEndTests(TempDirCase):
    """Drive run() with a fake checker and synthetic proofs; core audit is computed once."""

    @classmethod
    def setUpClass(cls):
        cls.core = verify.verify_core(ROOT)

    def setUp(self):
        super().setUp()
        manifest, self.leaves, _ = self.core
        self.root = self.tmp / 'root'
        (self.root / 'proofs').mkdir(parents=True)
        for name in ('cover.cnf', 'cover.lrat'):
            shutil.copy(ROOT / name, self.root / name)
        self.certs, self.gz = [], {}
        for rec in manifest:
            if 'base_clause' in rec:
                continue
            payload = f'proof of {rec["id"]}'.encode()
            gz = gzip.compress(payload, mtime=0)
            self.gz[rec['id']] = gz
            self.certs.append({'id': rec['id'], 'cnf_sha256': rec['cnf_sha256'],
                               'lrat_sha256': sha(payload), 'gzip_sha256': sha(gz),
                               'lrat_bytes': len(payload), 'gzip_bytes': len(gz)})
        (self.root / 'certificates.json').write_text(json.dumps(self.certs))
        (self.root / 'proofs' / 'c001.lrat.gz').write_bytes(self.gz['c001'])
        self.log = self.tmp / 'calls.log'
        self.checker = fake_checker(self.tmp, log=self.log)
        self.proofs = self.tmp / 'packs'
        self.proofs.mkdir()

    def go(self, *argv, checker=None):
        args = verify.parse_args(['--checker', str(checker or self.checker), *argv])
        messages = []
        with mock.patch.object(verify, 'verify_core', return_value=self.core):
            verify.run(args, self.root, log=lambda *a: messages.append(' '.join(map(str, a))))
        return messages

    def calls(self):
        return len(self.log.read_text().split()) if self.log.exists() else 0

    def write_packs(self, skip=(), pack_size=50):
        ids = [c['id'] for c in self.certs if c['id'] not in skip]
        for n, start in enumerate(range(0, len(ids), pack_size)):
            with zipfile.ZipFile(self.proofs / f'fssp5-proofs-{n}.zip', 'w', zipfile.ZIP_STORED) as zf:
                for cid in ids[start:start + pack_size]:
                    zf.writestr(f'{cid}.lrat.gz', self.gz[cid])

    def test_default_checks_cover_and_c001_only(self):
        self.go()
        self.assertEqual(self.calls(), 2)

    def test_default_rejects_missing_certificates(self):
        (self.root / 'certificates.json').unlink()
        with self.assertRaises(ValueError):
            self.go()

    def test_default_rejects_missing_bundled_proof(self):
        (self.root / 'proofs' / 'c001.lrat.gz').unlink()
        with self.assertRaises(ValueError):
            self.go()

    def test_default_rejects_corrupted_bundled_proof(self):
        path = self.root / 'proofs' / 'c001.lrat.gz'
        data = bytearray(path.read_bytes())
        data[len(data) // 2] ^= 0xFF   # the final gzip byte can already be 0x00, so flip a middle byte
        path.write_bytes(bytes(data))
        with self.assertRaises(ValueError):
            self.go()

    def test_corrupted_cover_proof_fails_via_checker(self):
        bad = fake_checker(self.tmp, stdout='c empty clause not derived', exit_code=1)
        with self.assertRaises(ValueError):
            self.go(checker=bad)

    def test_missing_checker_path(self):
        with self.assertRaises(ValueError):
            self.go(checker=self.tmp / 'absent')

    def test_all_proofs_from_packs(self):
        self.write_packs()
        self.go('--proofs', str(self.proofs))
        self.assertEqual(self.calls(), 1 + verify.LEAF_COUNT)

    def test_all_proofs_from_loose_files(self):
        for cid, gz in self.gz.items():
            (self.proofs / f'{cid}.lrat.gz').write_bytes(gz)
        self.go('--proofs', str(self.proofs))
        self.assertEqual(self.calls(), 1 + verify.LEAF_COUNT)

    def test_missing_proof_is_rejected(self):
        self.write_packs(skip=('c007',))
        with self.assertRaises(ValueError):
            self.go('--proofs', str(self.proofs))

    def test_extra_or_duplicate_proof_is_rejected(self):
        self.write_packs()
        (self.proofs / 'c007.lrat.gz').write_bytes(self.gz['c007'])
        with self.assertRaises(ValueError):
            self.go('--proofs', str(self.proofs))

    def test_wrong_proof_content_is_rejected(self):
        self.write_packs(skip=('c007',))
        (self.proofs / 'c007.lrat.gz').write_bytes(self.gz['c008'])
        with self.assertRaises(ValueError):
            self.go('--proofs', str(self.proofs))

    def test_bad_checker_output_is_fatal_for_leaves(self):
        self.write_packs()
        bad = fake_checker(self.tmp, stdout='s VERIFIED UNSAT extra')
        with self.assertRaises(ValueError):
            self.go('--proofs', str(self.proofs), checker=bad)

    def test_proofs_and_case_conflict(self):
        with self.assertRaises(SystemExit):
            verify.parse_args(['--proofs', str(self.proofs), '--case', 'c001'])

    def test_case_regeneration(self):
        cadical = write_script(self.tmp / 'cadical', ': > "$5"; exit 20')
        self.go('--case', 'c001', '--cadical', str(cadical))
        self.assertEqual(self.calls(), 2)

    def test_case_all(self):
        cadical = write_script(self.tmp / 'cadical', ': > "$5"; exit 20')
        self.go('--case', 'all', '--cadical', str(cadical))
        self.assertEqual(self.calls(), 1 + verify.LEAF_COUNT)

    def test_case_requires_unsat_exit_code(self):
        for code in (0, 10, 1):
            cadical = write_script(self.tmp / 'cadical', f'exit {code}')
            with self.subTest(code=code), self.assertRaises(ValueError):
                self.go('--case', 'c001', '--cadical', str(cadical))

    def test_unknown_case(self):
        with self.assertRaises(ValueError):
            self.go('--case', 'c000')
        with self.assertRaises(ValueError):
            self.go('--case', 'nonsense')


if __name__ == '__main__':
    unittest.main()
