"""50-digit high-precision mpmath verification for Nikiforov (2016) Problems 3.34 and 3.35."""

import mpmath as mp

mp.mp.dps = 55


def sym_eigs_mp(adj):
    n = len(adj)
    M = mp.matrix([[mp.mpf(adj[i][j]) for j in range(n)] for i in range(n)])
    evals, _ = mp.eigh(M)
    return sorted([mp.mpf(x) for x in evals], reverse=True)


def kyfan_from_eigs(evals, k):
    s = sorted([abs(x) for x in evals], reverse=True)
    return mp.fsum(s[:k])


def make_adj(n, edges):
    adj = [[0] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = 1
        adj[v][u] = 1
    return adj


def spider_adj(arms):
    edges = []
    idx = 1
    for length in arms:
        prev = 0
        for _ in range(length):
            edges.append((prev, idx))
            prev = idx
            idx += 1
    return make_adj(idx, edges)


def double_fork_adj(a1, b1, d, a2, b2):
    edges = [(i, i + 1) for i in range(d)]
    idx = d + 1
    for root, length in [(0, a1), (0, b1), (d, a2), (d, b2)]:
        prev = root
        for _ in range(length):
            edges.append((prev, idx))
            prev = idx
            idx += 1
    return make_adj(idx, edges)


def cycle_plus_edge_adj(m):
    edges = [(i, (i + 1) % m) for i in range(m)] + [(0, m)]
    return make_adj(m + 1, edges)


def path_eigs_mp(n):
    return [2 * mp.cos(j * mp.pi / (n + 1)) for j in range(1, n + 1)]


def dn_eigs_mp(n):
    return [mp.mpf(0)] + [2 * mp.cos((2 * j - 1) * mp.pi / (2 * n - 2)) for j in range(1, n)]


def cn_eigs_mp(n):
    return [2 * mp.cos(2 * j * mp.pi / n) for j in range(n)]


def dtilde_eigs_mp(n):
    return [mp.mpf(2), mp.mpf(-2), mp.mpf(0), mp.mpf(0)] + [
        2 * mp.cos(j * mp.pi / (n - 3)) for j in range(1, n - 3)
    ]


def verify_spectral_gap_hp():
    # Exact Lehmer root and tau_10 = sqrt(lambda_L) + 1/sqrt(lambda_L)
    lehmer_f = lambda t: t**10 + t**9 - t**7 - t**6 - t**5 - t**4 - t**3 + t + 1
    lam_L = mp.findroot(lehmer_f, mp.mpf("1.17628"))
    tau_10_formula = mp.sqrt(lam_L) + 1 / mp.sqrt(lam_L)

    A10 = spider_adj([1, 2, 6])
    tau_10_eig = sym_eigs_mp(A10)[0]
    assert abs(tau_10_formula - tau_10_eig) < mp.mpf("1e-45")
    assert tau_10_eig > mp.mpf(305) / 152
    assert tau_10_eig < mp.mpf(201) / 100

    beta_0 = mp.sqrt(2 + mp.sqrt(5))
    assert beta_0 > mp.mpf(37) / 18

    # All 9 obstruction trees
    obs = [
        ("K_{1,5}", spider_adj([1, 1, 1, 1, 1])),
        ("T(1,1,1,2)", spider_adj([1, 1, 1, 2])),
        ("T(2,2,3)", spider_adj([2, 2, 3])),
        ("T(1,3,4)", spider_adj([1, 3, 4])),
        ("T(1,2,6)", A10),
        ("H(1,1;1;1,2)", double_fork_adj(1, 1, 1, 1, 2)),
        ("H(1,1;2;1,2)", double_fork_adj(1, 1, 2, 1, 2)),
        ("H(1,1;3;1,2)", double_fork_adj(1, 1, 3, 1, 2)),
        ("H(1,1;4;1,2)", double_fork_adj(1, 1, 4, 1, 2)),
    ]
    for name, adj in obs:
        lam1 = sym_eigs_mp(adj)[0]
        if name == "T(1,2,6)":
            assert abs(lam1 - tau_10_eig) < mp.mpf("1e-45")
        else:
            assert lam1 > mp.mpf(201) / 100 > tau_10_eig

    # C_m + e > beta_0 for m = 3, 4, 5, 7, 11, 21, 35
    for m in [3, 4, 5, 7, 11, 21, 35]:
        lam1 = sym_eigs_mp(cycle_plus_edge_adj(m))[0]
        assert lam1 > beta_0

    print(f"HP_CHECK 1 PASS: tau_10 = {mp.nstr(tau_10_eig, 25)}, beta_0 = {mp.nstr(beta_0, 25)}")


def verify_smith_and_star_hp():
    for k in [2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 20]:
        for n in [2 * k + 2, 2 * k + 3, 6 * k * k, 6 * k * k + 1]:
            pn = kyfan_from_eigs(path_eigs_mp(n), k)
            dn = kyfan_from_eigs(dn_eigs_mp(n), k)
            dt = kyfan_from_eigs(dtilde_eigs_mp(n), k)
            assert dn > pn, f"D_n failed at k={k}, n={n}"
            assert dt > pn, f"Dtilde_n failed at k={k}, n={n}"
            if n >= 6 * k * k:
                cn = kyfan_from_eigs(cn_eigs_mp(n), k)
                assert cn > pn, f"C_n failed at k={k}, n={n}"

    # Star crossover at n = k^2 - 1, k^2, k^2 + 1
    assert 2 * mp.sqrt(6) < kyfan_from_eigs(path_eigs_mp(7), 3)
    assert 2 * mp.sqrt(7) > kyfan_from_eigs(path_eigs_mp(8), 3)
    for k in range(4, 21):
        assert 2 * mp.sqrt(k * k - 2) < kyfan_from_eigs(path_eigs_mp(k * k - 1), k)
        assert 2 * mp.sqrt(k * k) > kyfan_from_eigs(path_eigs_mp(k * k + 1), k)
        s_k2 = 2 * mp.sqrt(k * k - 1)
        p_k2 = kyfan_from_eigs(path_eigs_mp(k * k), k)
        if k <= 13:
            assert s_k2 > p_k2
        else:
            assert s_k2 < p_k2
    print("HP_CHECK 2 PASS: Smith families and exact star crossovers verified at 55 dps.")


def verify_tree_max_hp():
    # Even k = 2m: verify exact explicit lower bound and asymptotic second-order constant
    for m in [1, 2, 3, 4]:
        k = 2 * m
        for n in [3 * k + 1, 100, 1000, 10000]:
            q, r0 = divmod(n - 1, m)
            M = mp.zeros(m, m)
            for i in range(m):
                M[i, i] = mp.mpf(q + (1 if i < r0 else 0))
            for i in range(m - 1):
                M[i, i + 1] = mp.mpf(1)
                M[i + 1, i] = mp.mpf(1)
            evals, _ = mp.eigh(M)
            kf = 2 * mp.fsum(mp.sqrt(x) for x in evals)
            ub = mp.sqrt(2 * k * (n - 1))
            var_exact = mp.mpf(2 * (m - 1)) + mp.mpf(r0 * (m - r0)) / m
            explicit_lb = ub - (mp.power(m, mp.mpf("1.5")) * var_exact) / (2 * mp.power(n - 1, mp.mpf("1.5")))
            if m == 1:
                assert abs(kf - ub) < mp.mpf("1e-45")
            else:
                assert kf < ub
                assert kf >= explicit_lb, f"Even LB failed at k={k}, n={n}"
                if n == 10000:
                    asymp_gap = (mp.power(m, mp.mpf("1.5")) * var_exact) / (4 * mp.power(n - 1, mp.mpf("1.5")))
                    rel_err = abs((ub - kf) - asymp_gap) / asymp_gap
                    assert rel_err < mp.mpf("1e-3")

    # Odd k = 2m + 1: verify explicit Weyl lower bound
    for m in [1, 2, 3, 4]:
        k = 2 * m + 1
        for n in [10 * k - 4, 200, 2000]:
            # S = floor(m * 4*(n-1)/(2k-1) + 1/2) exact integer rounding
            num = 8 * m * (n - 1) + (2 * k - 1)
            S = num // (2 * (2 * k - 1))
            q, r0 = divmod(S, m)
            w = [q + (1 if i < r0 else 0) for i in range(m)] + [(n - 1) - S]
            M = mp.zeros(m + 1, m + 1)
            for i in range(m + 1):
                M[i, i] = mp.mpf(w[i])
            for i in range(m):
                M[i, i + 1] = mp.mpf(1)
                M[i + 1, i] = mp.mpf(1)
            evals, _ = mp.eigh(M)
            mus = sorted([mp.mpf(x) for x in evals], reverse=True)
            kf = 2 * mp.fsum(mp.sqrt(x) for x in mus[:m]) + mp.sqrt(mus[m])
            ub = mp.sqrt((2 * k - 1) * (n - 1))
            c_explicit = mp.power(2 * k - 1, mp.mpf("1.5")) * mp.mpf(49 * m + 100) / 64
            explicit_lb = ub - c_explicit / mp.power(n - 1, mp.mpf("1.5"))
            assert kf < ub
            assert kf >= explicit_lb, f"Odd LB failed at k={k}, n={n}"

    # Verify D(2, 2) exact equality for k = 3
    A_D22 = make_adj(6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
    kf_D22 = kyfan_from_eigs(sym_eigs_mp(A_D22), 3)
    assert abs(kf_D22 - mp.mpf(5)) < mp.mpf("1e-45")
    print("HP_CHECK 3 PASS: Problem 3.35 upper/lower bounds and D(2,2) verified at 55 dps.")


def main():
    verify_spectral_gap_hp()
    verify_smith_and_star_hp()
    verify_tree_max_hp()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
