# Reproducibility pack: Erdős #143 and Collatz

Two folders, each with its own README, scripts and logs (the logs are the real outputs of the runs):

* `erdos143/` - independent partial checks of the candidate counterexample of M. Apicella (October 2026) and of the
  denominator proposition added to the paper: exact-integer reimplementation of the combinatorial device with controls,
  small-parameter lemma tests, witnesses for the selection lemma, exact integer-programming comparisons of integers and
  rationals, the per-denominator weight bound, and `Core143.lean` (core Lean 4.24.0, no Mathlib).
  **Not a verification** of the claim: I did not run the Lean kernel check of the repository's own formalization, but its public
  GitHub workflow built and audited it successfully on the October 26 head commit (see the verification note, section 15).
* `collatz/` - the computational claims of the note "Collatz cycle equation: proved, verified, open": thresholds from
  verification bounds, the L_r lemma, exact identities, exhaustive search over words with entries 1 and 2 (now to p = 31),
  extremal-state facts, a CRT enumeration, and a random-model heuristic (a heuristic, not a theorem).
  **Not a proof** of anything about the conjecture, which is open.

Dependencies: Python 3 with `gmpy2`, `numpy`, `scipy`, `mpmath`; `gcc`; Lean 4.24.0 for `Core143.lean`. Packages installed
with `pip` do not persist in some sandboxes, so install and run in the same command.
