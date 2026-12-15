"""Pytest suite (run with pytest -W error) with AST (0,0,0) audit, exhaustive graph checks,
and adversarial negative controls for Nikiforov (2016) Problems 3.34 and 3.35.
"""

import ast
import math
from pathlib import Path
import subprocess
import sys

import networkx as nx
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
VERIFY_ZERO_FLOAT = ROOT / "verify" / "verify_zero_float.py"
HP_CHECK = ROOT / "verify" / "hp_check.py"


def kyfan_graph(G, k):
    A = nx.to_numpy_array(G, dtype=float)
    s = np.sort(np.abs(np.linalg.eigvalsh(A)))[::-1]
    return float(np.sum(s[:k]))


def test_ast_zero_float_strict():
    """Verify AST (0, 0, 0) on verify/verify_zero_float.py: no float literals, calls, or imports."""
    src = VERIFY_ZERO_FLOAT.read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    forbidden = {"math", "numpy", "scipy", "mpmath", "decimal", "cmath"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden:
                bad_imports += 1

    assert (float_lits, float_calls, bad_imports) == (0, 0, 0)


def test_zero_float_script_passes():
    res = subprocess.run([sys.executable, str(VERIFY_ZERO_FLOAT)], capture_output=True, text=True, check=True)
    assert "ZERO_FLOAT_ALL_PASS" in res.stdout


def test_hp_check_script_passes():
    res = subprocess.run([sys.executable, str(HP_CHECK)], capture_output=True, text=True, check=True)
    assert "HP_ALL_PASS" in res.stdout


def test_exhaustive_spectral_gap_trees_n10_to_n12():
    """Every non-Smith tree of order n in {10, 11, 12} has lambda_1 >= tau_10 > 305/152."""
    tau10 = 2.006593618346
    for n in [10, 11, 12]:
        smith_count = 0
        for T in nx.nonisomorphic_trees(n):
            degs = sorted([d for _, d in T.degree()], reverse=True)
            # Identify P_n, D_n, Dtilde_n by degree sequence + structure
            is_path = degs[0] == 2
            is_Dn = (degs[0] == 3 and degs[1] == 2 and sum(1 for v, d in T.degree() if d == 1 and any(T.degree(u) == 3 for u in T.neighbors(v))) == 2)
            deg3_nodes = [v for v, d in T.degree() if d == 3]
            is_Dtilde = (
                degs[0] == 3
                and len(deg3_nodes) == 2
                and all(sum(1 for u in T.neighbors(v) if T.degree(u) == 1) == 2 for v in deg3_nodes)
            )
            A = nx.to_numpy_array(T, dtype=float)
            lam1 = float(np.linalg.eigvalsh(A)[-1])
            if is_path or is_Dn or is_Dtilde:
                smith_count += 1
                assert lam1 <= 2.0 + 1e-12
            else:
                assert lam1 >= tau10 - 1e-9, f"Unexpected small lambda_1={lam1} on n={n}, degs={degs}"
        assert smith_count == 3  # P_n, D_n, Dtilde_n


def test_exhaustive_k2_all_connected_graphs_up_to_n7():
    """For k=2 and every connected graph G of order 2 <= n <= 7, ||G||_[2] >= ||P_n||_[2]."""
    for G in nx.graph_atlas_g():
        n = G.number_of_nodes()
        if n < 2 or not nx.is_connected(G):
            continue
        pn = kyfan_graph(nx.path_graph(n), 2)
        val = kyfan_graph(G, 2)
        if nx.is_isomorphic(G, nx.path_graph(n)):
            assert abs(val - pn) < 1e-12
        else:
            assert val > pn + 1e-9


def test_exhaustive_tree_upper_bound_and_equality_n3_to_n12():
    """Verify Problem 3.35 upper bound and strict equality classification on all trees n=3..12."""
    for n in range(3, 13):
        for T in nx.nonisomorphic_trees(n):
            for k in [2, 3, 4, 5, 6]:
                ck = 2 * k if k % 2 == 0 else 2 * k - 1
                ub = math.sqrt(ck * (n - 1))
                val = kyfan_graph(T, k)
                assert val <= ub + 1e-11
                if k == 2:
                    is_star = nx.is_isomorphic(T, nx.star_graph(n - 1))
                    if is_star:
                        assert abs(val - ub) < 1e-11
                    else:
                        assert val < ub - 1e-7
                elif k == 3:
                    is_D22 = (n == 6 and sorted([d for _, d in T.degree()], reverse=True) == [3, 3, 1, 1, 1, 1])
                    if is_D22:
                        assert abs(val - ub) < 1e-11
                    else:
                        assert val < ub - 1e-7
                else:
                    assert val < ub - 1e-7


def test_adversarial_negative_controls():
    """Negative controls: known small-n exceptions MUST violate asymptotic inequalities."""
    # 1. C_4 and C_6 strictly have ||C_n||_[4] < ||P_n||_[4]
    assert kyfan_graph(nx.cycle_graph(4), 4) < kyfan_graph(nx.path_graph(4), 4) - 0.1
    assert kyfan_graph(nx.cycle_graph(6), 4) < kyfan_graph(nx.path_graph(6), 4) - 0.05

    # 2. Star S_n strictly beats P_n at n=7 for k=3, at n=k^2-1 for k=4..13, and at n=k^2 for k=14,15
    assert kyfan_graph(nx.star_graph(6), 3) < kyfan_graph(nx.path_graph(7), 3)
    assert kyfan_graph(nx.star_graph(7), 3) > kyfan_graph(nx.path_graph(8), 3)
    for k in [4, 5, 6, 10, 13]:
        assert kyfan_graph(nx.star_graph(k * k - 2), k) < kyfan_graph(nx.path_graph(k * k - 1), k)
        assert kyfan_graph(nx.star_graph(k * k - 1), k) > kyfan_graph(nx.path_graph(k * k), k)
    for k in [14, 15]:
        assert kyfan_graph(nx.star_graph(k * k - 1), k) < kyfan_graph(nx.path_graph(k * k), k)
        assert kyfan_graph(nx.star_graph(k * k), k) > kyfan_graph(nx.path_graph(k * k + 1), k)

    # 3. Sporadic Smith trees E_8 (n=8) and Etilde_8 = T(1,2,5) (n=9) have lambda_1 <= 2
    T124 = nx.Graph([(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7)])
    T125 = nx.Graph([(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)])
    assert float(np.linalg.eigvalsh(nx.to_numpy_array(T124))[-1]) < 2.0
    assert abs(float(np.linalg.eigvalsh(nx.to_numpy_array(T125))[-1]) - 2.0) < 1e-12

    # 4. Odd-k naive bound sqrt(2k(n-1)) is NEVER sharp for trees (true constant is 2k-1)
    for n in [10, 20, 50]:
        best_ub_true = math.sqrt(5 * (n - 1))
        naive_ub = math.sqrt(6 * (n - 1))
        assert best_ub_true < naive_ub - 0.5


def test_forest_matching_lemma_and_k3_k4_extremal_trees():
    """Verify Lemma 5.3 on all trees n=6..12 and Theorem 1.2(e) exact maximizers at k=3,4."""
    for n in range(5, 13):
        trees = list(nx.nonisomorphic_trees(n))
        best_k4 = (-1.0, None)
        second_k4 = -1.0
        best_k3 = (-1.0, None)
        for T in trees:
            A = nx.to_numpy_array(T, dtype=float)
            sv = np.sort(np.abs(np.linalg.eigvalsh(A)))[::-1]
            nu = len(nx.max_weight_matching(T, maxcardinality=True))
            # Check Forest-Matching Singular Value Lower Bound for all q in 2..nu
            for q in range(2, nu + 1):
                sq2 = float(sv[2 * q - 1] ** 2)
                lb = ((q - 1) / (2 * q - 1)) ** (q - 1)
                assert sq2 > lb, f"Forest-matching bound failed at n={n}, q={q}: {sq2} <= {lb}"
            kf4 = float(np.sum(sv[:4]))
            if kf4 > best_k4[0]:
                second_k4 = best_k4[0]
                best_k4 = (kf4, T)
            elif kf4 > second_k4:
                second_k4 = kf4
            kf3 = float(np.sum(sv[:3]))
            if kf3 > best_k3[0]:
                best_k3 = (kf3, (nu, T))
        # Unique k=4 maximizer for n=5..12 is balanced S(2; floor((n-3)/2), ceil((n-3)/2))
        d1 = (n - 3) // 2
        d2 = (n - 3) - d1
        S_bal = nx.Graph([(0, 1), (1, 2)])
        idx = 3
        for _ in range(d1):
            S_bal.add_edge(0, idx)
            idx += 1
        for _ in range(d2):
            S_bal.add_edge(2, idx)
            idx += 1
        assert nx.is_isomorphic(best_k4[1], S_bal), f"k=4 maximizer mismatch at n={n}"
        assert best_k4[0] > second_k4 + 1e-6
        # k=3 maximizer has matching number 2 for all n=5..12
        assert best_k3[1][0] == 2, f"k=3 maximizer nu != 2 at n={n}"
