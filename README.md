# Resolution of Nikiforov's Extremal Ky Fan k-Norm Problems for Connected Graphs and Trees

Companion verification repository for **Lluis Eriksson**, *Resolution of Nikiforov's Extremal Ky Fan k-Norm Problems for Connected Graphs and Trees* (December 2026), resolving Problems 3.34 and 3.35 of V. Nikiforov, *Beyond graph energy: norms of graphs and matrices*, Linear Algebra Appl. 506 (2016), 82 to 138 (`arXiv:1510.02850`).

## Main Results

1. **Problem 3.34 (Minimal Ky Fan k-norm of connected graphs):**
   - For every integer `k >= 2` and every `n >= N_0(k) := (4 k^2)^{D_0(k)} + 1` with `D_0(k) := floor(8 sqrt(k(k+1)(k+3))) - 1`, every connected graph `G` of order `n` satisfies `||G||_[k] >= ||P_n||_[k]`, with equality if and only if `G` is isomorphic to the path `P_n`.
   - For `k = 2`, the inequality holds unconditionally for all `n >= 2`.
   - For every `k >= 3`, the exact star-versus-path crossover is `n_*(3) = 7`, `n_*(k) = k^2 - 1` (`4 <= k <= 13`), and `n_*(k) = k^2` (`k >= 14`).

2. **Problem 3.35 (Maximal Ky Fan k-norm of trees):**
   - With `c_k = 2k` (`k` even) and `c_k = 2k - 1` (`k` odd), every tree `T` of order `n >= 2` satisfies `||T||_[k] <= sqrt(c_k (n - 1))`.
   - Equality holds if and only if `T = S_n` (`k = 1, 2`), if and only if `T = D(2, 2)` of order `6` (`k = 3`), and never for any `k >= 4`.
   - Explicit 2-subdivided hub paths `Q(r; d_1, ..., d_r)` match the upper bound to within `O_k(n^{-3/2})` for all `k >= 2`, pinning down the exact two-term expansion `max ||T||_[k] = sqrt(c_k n) - sqrt(c_k)/(2 sqrt(n)) + O_k(n^{-3/2})`.

## Five-Layer Verification

- `verify/verify_zero_float.py`: Strict AST `(0, 0, 0)` exact rational/integer verifier.
- `verify/hp_check.py`: 55-digit arbitrary-precision `mpmath` verifier (`HP_ALL_PASS`).
- `verify/check_tex_constants.py`: Digit-for-digit constant cross-check across `paper/main.tex`, `verify/verify_zero_float.py`, and `lean/NikiforovKyFan/Main.lean`.
- `tests/test_suite.py`: `pytest -W error` suite with exhaustive small-graph checks and adversarial negative controls.
- `lean/`: Pure `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, 26 theorems, zero `sorry`/`admit`/`native_decide`, axioms strictly contained in `{propext, Quot.sound}`).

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
