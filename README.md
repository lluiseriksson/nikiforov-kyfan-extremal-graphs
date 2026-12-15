# Polynomial-Threshold Resolution of Nikiforov's Problem 3.34 and Extremal Tree Analysis for Problem 3.35 on Ky Fan k-Norms

Companion verification repository for **Lluis Eriksson**, *Polynomial-Threshold Resolution of Nikiforov's Problem 3.34 and Extremal Tree Analysis for Problem 3.35 on Ky Fan k-Norms* (December 2026), addressing Problems 3.34 and 3.35 of V. Nikiforov, *Beyond graph energy: norms of graphs and matrices*, Linear Algebra Appl. 506 (2016), 82 to 138 (`arXiv:1510.02850`).

## Main Results

1. **Problem 3.34 (Minimal Ky Fan k-norm of connected graphs):**
   - For every integer `k >= 2`, with `L(k) := floor(8 sqrt(k(k+1)(k+3)))` and polynomial threshold `N_0(k) := (k - 1)(L(k) + 1)((k^2 - 1) + (k^2 - 2)^2 L(k)) + 1 = 64 k^8 + O(k^7)`, every connected graph `G` of order `n >= N_0(k)` satisfies `||G||_[k] >= ||P_n||_[k]`, with equality if and only if `G` is isomorphic to the path `P_n`.
   - For `k = 2`, a self-contained proof establishes `||G||_[2] >= ||P_n||_[2]` unconditionally for all `n >= 2` (equality iff `G = P_n`).
   - For every `k >= 3`, the exact star-versus-path crossover is `n_*(3) = 7`, `n_*(k) = k^2 - 1` (`4 <= k <= 13`), and `n_*(k) = k^2` (`k >= 14`), with all 19 remaining finite rational certificates printed in Table 2.

2. **Problem 3.35 (Maximal Ky Fan k-norm of trees):**
   - With `c_k = 2k` (`k` even) and `c_k = 2k - 1` (`k` odd), every tree `T` of order `n >= 2` satisfies `||T||_[k] <= sqrt(c_k (n - 1))`.
   - Equality holds if and only if `T = S_n` (`k = 1, 2`), if and only if `T = D(2, 2)` of order `6` (`k = 3`), and never for any `k >= 4`.
   - Explicit 2-subdivided hub paths `Q(r; d_1, ..., d_r)` establish `0 <= sqrt(c_k(n-1)) - max ||T||_[k] <= C_k (n-1)^{-3/2}` for all `k >= 2`, giving the exact two-term expansion `sqrt(c_k n) - sqrt(c_k)/(2 sqrt(n)) + O_k(n^{-3/2})`.
   - A forest-matching singular value lower bound `s_q(F)^2 > ((q-1)/(2q-1))^{q-1}` implies that for every `k >= 2` and all sufficiently large `n`, every maximizing tree has matching number `nu(T^*) = ceil(k/2)`. In particular, for `k = 4` and every `n >= 9` (as well as `n = 5`, and verified for `n = 6, 7, 8`), the balanced subdivided star `S(2; floor((n-3)/2), ceil((n-3)/2))` is the unique maximizer; for `k = 3` and every `n >= 4`, every maximizer lies in `{D(d_1, d_2)} union {S(2; d_1, d_2)}`.

## Five-Layer Verification

- `verify/verify_zero_float.py`: Strict AST `(0, 0, 0)` exact rational/integer verifier.
- `verify/hp_check.py`: 55-digit arbitrary-precision `mpmath` verifier (`HP_ALL_PASS`).
- `verify/check_tex_constants.py`: Digit-for-digit constant cross-check across `paper/main.tex`, `verify/verify_zero_float.py`, and `lean/NikiforovKyFan/Main.lean`.
- `tests/test_suite.py`: `pytest -W error` suite with exhaustive small-graph checks, Forest-Matching Lemma checks, `k = 3, 4` extremal tree checks, and adversarial negative controls.
- `lean/`: Pure `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, 34 algebraic, polynomial, and Diophantine theorems, axioms strictly contained in `{propext, Quot.sound}`).

## Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
python verify/check_tex_constants.py
pytest -W error -v
cd lean && lake build && lake env lean NikiforovKyFan/AuditAxioms.lean
```

## License

MIT License (Copyright 2026 Lluis Eriksson).
