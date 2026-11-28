# Erdős #143: reproducibility pack for the independent checks

**What this is.** The scripts and logs behind the notes "Erdős #143: independent verification notes on the candidate
counterexample" and the paper revision. Everything here is an independent *partial* check of the claim of
M. Apicella (preprint of October 2, 2026, revised October 26, 2026; repository `mapice/erdos-143-candidate-disproof`).

**What this is not.** It is not a verification of the claim, and the author of these checks did not run the Lean kernel check
of the repository's own formalization (`bash scripts/verify.sh`, which needs Mathlib cache access). However, the repository's
public GitHub Actions workflow "Verify Lean proof" (which runs `lake build`, the axiom and statement audits and the manuscript
check on GitHub-hosted runners) completed successfully on commit `a3af684` of October 26, 2026, the current head: run 4,
3 m 38 s; the run for the previous commit failed after 26 s. I read the run list, not the logs. See section 15 of the
verification note. Independent expert review is still pending.

Dependencies: Python 3 with `gmpy2`, `numpy`, `scipy` (`pip install gmpy2 numpy scipy`); Lean 4.24.0 for `Core143.lean`.
The logs in `logs/` are the real outputs of the runs described below.

## Contents

| File | What it checks | Command | Observed result (see `logs/`) |
| --- | --- | --- | --- |
| `Core143.lean`, `core143_kernel_check.log` | In core Lean 4.24.0 (no Mathlib): the arithmetic core of the separation argument (Lemmas 2.4 and 2.5), separation of a new point from every kind of old point, the induction step, and the primitivity step used for the denominator proposition | `lean Core143.lean` | exit status 0, no `sorry`; axiom reports list only `propext`, `Classical.choice`, `Quot.sound` |
| `apicella_construction_test.py` | Exact-integer reimplementation of the combinatorial device; counts violating pairs of the separation property and failures of the invariants | `python3 apicella_construction_test.py T1` (also `T2`, `C1`, `C2`, `C4`) | T1: one round, D = 48, 3 blocks, 16 points, 0 violations, 0 invariant failures. T2: two rounds, 4,008 points, round-2 grid with 401 digits, 0 violations (75 s). Controls: C1 (wrong grid 2^1400) 12 violating pairs; C2 (residue filter skipped) 6 violating pairs and 6 invariant failures; C4 (labels multiples of an old private prime) 80 violating pairs and 10 invariant failures |
| `apicella_lemma_tests.py` | Small-parameter checks of the lemma on the excluded residue classes and of the grid identity | `python3 apicella_lemma_tests.py` (about 160 s) | 178,988,958 pairs tested, 0 violations, density bound 3/D holds; 15,624 grid-identity instances, 0 mismatches |
| `selection_witness.py` | Explicit finite primitive sets (level sets of Omega) of weight above 1/6 above a threshold N, inside periodic sets of density above 2/3 | `python3 selection_witness.py 2e7` | Witnesses exist for N = 2, 50, 1000 in all three sets; none up to 2 x 10^7 for N = 10^4 and 10^5 (for example, third set: 0.1404 and 0.0873) |
| `ilp_integers_vs_rationals.py` | Exact maxima of the weight over dilation-separated sets on the grid (1/q)Z (integer programming, HiGHS) | `... windows` and `... bigN` | Rational grids give exactly the integer optimum in every window and every N tested (up to N = 220), and the optimum equals the sum over primes |
| `denominator_bound_check.py` | Per-denominator weight bound used in the proposition on weight and denominators | `python3 denominator_bound_check.py` | Maximum weight per exact denominator d is below the bound d(2 C0 + (1 + ln J)/ln 2) for d = 1..12 (ratios 0.08 to 0.84), and the optimal numerator sets are primitive |

## Notes on interpretation

* In test T1 the third block uses an auxiliary number G that is not prime (the log line says `primeG=False`), because finding
  a 7,896-digit prime is expensive; the separation property does not depend on it in this test, but the construction in the
  preprint requires a prime, so T1 is a test of the arithmetic, not a literal run of the construction.
* In T2 the round-2 auxiliary number is relaxed to be coprime to all old private primes (log line `G relaxed`).
* The sizes in T1 and T2 show how fast the numbers grow even within one round: block 3 of T1 already has labels of about 657
  digits. A literal run of the construction at its true parameters over many rounds is not possible.
* `selection_witness.py` and the integer-programming scripts give evidence at small scales only; they do not prove the
  selection lemma and say nothing for or against the claim at the astronomically large scales where the preprint's
  construction operates.
* The weight function is w(x) = 1/(x log x). Primitive means that no element divides another.

## What a reviewer would still need

The Lean kernel check of the repository, an expert reading of the selection lemma's formalization (the October 26
revision contains a new, shorter logarithmic proof), and a compilation of the bridge file that derives the negation of the
Formal Conjectures statement from the repository's main theorem.
