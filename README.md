# Five-state firing squad: N*_id = 12 for the identity column of Giam's Proposition 7.3

Giam's Proposition 7.3 (five states `L G A B F`, `F` the firing state) leaves the
threshold `N*_id` of the identity column as **12 or 13**. This repository contains
the data and checkers showing that it is **12**: one rule in the class
synchronizes every length `2..12`, and no rule in the class synchronizes every
length `2..13`. It claims nothing beyond the statement below and the checks
listed here.

## Statement

Consider deterministic one-dimensional rules `(left, centre, right) -> state`
on a line of `n` cells, started from `G L^(n-1)`, with these constraints:

* **Weak B1.** For an interior triple with centre `G`, the output is `G`
  unless both neighbours are `G`.
* **Identity B2, interior only.** Interior rules are reflection symmetric:
  `f(l,c,r) = f(r,c,l)`.
* **Boundary arbitrary,** subject only to quiescence: `f(L,L,L) = f(L,L,*) = L`.

Say that a rule *synchronizes length `n`* if every cell enters `F` at time
`2n-2` and no cell has entered `F` earlier.

1. **Lower bound.** There is a rule in this class that synchronizes every
   length `2 <= n <= 12`.
2. **Upper bound.** No rule in this class synchronizes every length
   `2 <= n <= 13`.

Hence `N*_id = 12`: 12 is the largest `N` for which one rule in the class
synchronizes all of `2..N` at first firing `2n-2`.

The original statement, the published witness and the CNF encoder are pinned
upstream at commit `c23de615b5d9d86b2c718a5b8887b5c7b016f4f6` of
`giamkiakeng/proj1`:

* [fssp5/search5/README.md](https://github.com/giamkiakeng/proj1/blob/c23de615b5d9d86b2c718a5b8887b5c7b016f4f6/fssp5/search5/README.md)
* [balzer_noborder12.txt](https://github.com/giamkiakeng/proj1/blob/c23de615b5d9d86b2c718a5b8887b5c7b016f4f6/fssp5/paper/supplementary/results/balzer_noborder12.txt) (witness)
* [balzer.py](https://github.com/giamkiakeng/proj1/blob/c23de615b5d9d86b2c718a5b8887b5c7b016f4f6/fssp5/paper/supplementary/src/balzer.py)
* [gencnf.py](https://github.com/giamkiakeng/proj1/blob/c23de615b5d9d86b2c718a5b8887b5c7b016f4f6/fssp5/paper/supplementary/src/gencnf.py) (encoder)

## Lower bound

[`witness.txt`](witness.txt) is the rule table (the published witness).
Two independent checks:

* [`verify.py`](verify.py) replays it directly: domain, quiescence, interior
  reflection, weak B1, and synchronization of every `n = 2..12` at tick
  `2n-2` with no earlier `F`.
* [`formal/Witness.lean`](formal/Witness.lean) reads the same table at
  elaboration time and proves in the Lean kernel (Lean 4.19.0) the two
  theorems `witness_in_class` and `witness_synchronizes`, both by `decide`.
  Both compile, and `#print axioms` reports no axioms for either.

## Upper bound

The upper bound is a SAT refutation, assembled as follows.

* **CNF.** [`full.cnf.gz`](full.cnf.gz) is a spacetime CNF with 2556
  variables and 144709 clauses. Its variables are the rule-table entries for
  the class plus the cell states of the required runs for `n = 2..13`.
  [`semantics.py`](semantics.py) audits that every clause is justified by a
  direct simulation of the rule semantics (no early firing, determinism,
  weak B1, reflection, quiescence). [`sparse.cnf.gz`](sparse.cnf.gz) is a
  sub-formula used by some leaves; `verify.py` checks it is one.
* **Case split.** The refutation is a cover of the search space by 125 cubes
  in [`manifest.json`](manifest.json): 2 are base clauses already present in
  the CNF (their negated cubes are original clauses), and 123 are proof
  leaves. Each leaf's manifest entry stores the cube, the CNF it refers to
  (`full` or `sparse`), the SHA-256 of the exact leaf CNF (CNF plus unit
  clauses), and the original checker receipt. Two leaves use the weaker
  (sparse) formula.
* **Symmetry.** The `A <-> B` state swap is verified on the full CNF to be an
  automorphism of the clause set, which is what the cover uses.
* **Global cover CNF.** [`cover.cnf`](cover.cnf) is a separate, exact
  251-clause formula. It contains the explicit GLL output requirement (the
  rule for `(G,L,L)` must output some state, as in the original CNF) plus, for
  each of the 125 proven cubes, the clause excluding that cube and the clause
  excluding its `A <-> B` swapped copy. It therefore asks: *can an assignment
  that obeys the GLL output requirement avoid all proven cubes and their
  swapped copies?* [`cover.lrat`](cover.lrat) is a refutation of it, so the
  answer is no: every case is inside a proven cube or its swap.
* **Leaf proofs.** Each leaf is refuted by an LRAT proof, archived trimmed and
  gzip-compressed. [`certificates.json`](certificates.json) lists, for each of
  the 123 leaves, `id`, `cnf_sha256`, `lrat_sha256`, `gzip_sha256`,
  `lrat_bytes` and `gzip_bytes` (the hashes and sizes of the uncompressed
  trimmed proof and its `.lrat.gz`). One proof, `proofs/c001.lrat.gz`, is
  bundled here. All 123 are distributed as external ZIP packs
  (`fssp5-proofs-NN.zip`, flat members `cNNN.lrat.gz`) with their own
  `SHA256SUMS`, outside this repository because of their size. At the time of
  review the packs are local files only; this README does not link to them.

Each archived proof is checked afresh against its reconstructed leaf CNF with
[`cake_lpr`](vendor/cake_lpr), the HOL4/CakeML formally verified LRAT checker
(upstream commit `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`). The vendored
directory holds the unmodified C ABI shim (`basis_ffi.c`), the assembly
(`cake_lpr.S`, `cake_lpr_arm8.S`), the `Makefile` and the BSD
[`LICENSE`](vendor/cake_lpr/LICENSE); file hashes are in
[`cake_lpr.sha256`](vendor/cake_lpr/cake_lpr.sha256). `verify.py` compiles the
vendored sources itself; to build by hand use `make -C vendor/cake_lpr`.

## What is verified, and by what

* **Lower bound.** Checked by the Lean kernel (optional step) and, independently,
  by a Python replay in `verify.py`.
* **LRAT proof steps.** Checked by `cake_lpr`, a formally verified checker. If
  it accepts a proof for a CNF, that CNF is unsatisfiable (this relies on its
  C shim, the compiler and the machine, which are not verified).
* **Everything else is Python** (`verify.py`, `semantics.py`): the semantic audit
  of the CNF against a direct simulation of the rules, reconstruction of leaf
  CNFs from the cubes, hash comparisons, the cover construction and the
  `A <-> B` automorphism check. There is no kernel-checked or verified-checker
  proof of these parts, and **no end-to-end Lean proof of the upper bound**.
* **Not trusted:** the SAT solver (CaDiCaL/Kissat) and the upstream encoder.
  Their output is not taken on faith: the CNF is audited against the rule
  semantics by `semantics.py`, and the refutations are re-checked by
  `cake_lpr`. If those checks pass, nothing depends on the solver or encoder
  being correct. The residual trust is in the audit and glue code above.
* The claim is limited to the stated class and to lengths up to 13.

## Requirements

* Python 3.11 or newer (standard library only).
* A C compiler available as `cc` (used to build `cake_lpr`).
* macOS or Linux on x86_64 or arm64.
* Optional: Lean 4.19.0 for the witness proof; CaDiCaL only for `--case`.

## Checking

Run from the repository root.

```
python3 -B verify.py
```
Default: witness replay, CNF audit, hash and automorphism checks, the cover
and its proof, and a fresh check of the bundled leaf proof `c001`.

```
python3 -B verify.py --proofs /path/to/packs
```
Checks all 123 leaf proofs from the external packs (extracted or as the
distributed ZIP files) against `certificates.json` and fresh `cake_lpr` runs.

```
python3 -B -m unittest
```
Unit tests.

```
lean formal/Witness.lean
```
Lean kernel check of the witness (optional; Lean 4.19.0).

```
python3 -B verify.py --case all --cadical /path/to/cadical
```
Regenerates every leaf proof with CaDiCaL and checks it (long-running);
`--case cNNN` does one leaf.
