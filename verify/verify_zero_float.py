"""Exact zero-float rational/integer verification for Nikiforov (2016) Problems 3.34 and 3.35.

Strict AST (0, 0, 0): zero float literals, zero float() calls, zero floating-point modules.
Every certificate in this file is computed purely over Z and Q (Python int and fractions.Fraction).
"""

from fractions import Fraction
import sys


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


def rayleigh_exact(adj, vec):
    n = len(adj)
    assert len(vec) == n
    num = 0
    for i in range(n):
        vi = vec[i]
        row = adj[i]
        for j in range(n):
            if row[j]:
                num += vi * row[j] * vec[j]
    den = sum(v * v for v in vec)
    assert den > 0
    return num, den, Fraction(num, den)


def mat_mul_int(A, B):
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik:
                for j in range(n):
                    C[i][j] += aik * B[k][j]
    return C


def charpoly_faddeev_exact(A):
    """Exact characteristic polynomial det(x I - A) = sum_{j=0}^n c_j x^{n-j} over Z."""
    n = len(A)
    coeffs = [1]
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        M = mat_mul_int(A, B) if k > 1 else [row[:] for row in A]
        tr = sum(M[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k
        coeffs.append(ck)
        B = [[M[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    # Verify Cayley-Hamilton: A * B_n = 0
    zero_check = mat_mul_int(A, B)
    assert all(zero_check[i][j] == 0 for i in range(n) for j in range(n))
    return coeffs


def poly_eval_frac(coeffs, x):
    """Evaluate sum_{j=0}^d coeffs[j] * x^{d - j} at Fraction x."""
    acc = Fraction(0)
    for c in coeffs:
        acc = acc * x + c
    return acc


def poly_shift_coeffs(coeffs, shift):
    """Exact Taylor expansion coefficients of P(shift + y) = sum_{m=0}^d b_m y^m."""
    d = len(coeffs) - 1
    # Start with P(x) in ascending powers: a[j] = coeff of x^j
    a = [Fraction(c) for c in reversed(coeffs)]
    # Substitute x = shift + y via binomial expansion
    out = [Fraction(0)] * (d + 1)
    # Precompute binomials
    binom = [[0] * (d + 1) for _ in range(d + 1)]
    for n in range(d + 1):
        binom[n][0] = 1
        for k in range(1, n + 1):
            binom[n][k] = binom[n - 1][k - 1] + binom[n - 1][k]
    for j in range(d + 1):
        aj = a[j]
        if aj == 0:
            continue
        p_shift = Fraction(1)
        for m in range(j, -1, -1):
            # coeff of y^m in (shift + y)^j is binom[j][m] * shift^{j - m}
            out[m] += aj * binom[j][m] * p_shift
            p_shift *= shift
    return out


def poly_mul_int(p, q):
    """Multiply polynomials in ascending powers of t."""
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_pow_int(p, e):
    res = [1]
    for _ in range(e):
        res = poly_mul_int(res, p)
    return res


def verify_obstructions_and_lehmer():
    """Verify all 9 finite obstruction trees, charpoly of T(1,2,6), and Lehmer polynomial."""
    obstructions = [
        ("K_{1,5}", spider_adj([1, 1, 1, 1, 1]), [10, 4, 4, 4, 4, 4], Fraction(201, 100)),
        ("T(1,1,1,2)", spider_adj([1, 1, 1, 2]), [10, 5, 5, 5, 6, 3], Fraction(201, 100)),
        ("T(2,2,3)", spider_adj([2, 2, 3]), [10, 7, 3, 7, 3, 7, 5, 2], Fraction(201, 100)),
        ("T(1,3,4)", spider_adj([1, 3, 4]), [10, 5, 7, 5, 2, 8, 6, 4, 2], Fraction(201, 100)),
        ("T(1,2,6)", spider_adj([1, 2, 6]), [200, 100, 133, 66, 169, 139, 110, 82, 54, 27], Fraction(305, 152)),
        ("H(1,1;1;1,2)", double_fork_adj(1, 1, 1, 1, 2), [9, 10, 5, 5, 5, 6, 3], Fraction(201, 100)),
        ("H(1,1;2;1,2)", double_fork_adj(1, 1, 2, 1, 2), [9, 9, 10, 4, 4, 5, 6, 3], Fraction(201, 100)),
        ("H(1,1;3;1,2)", double_fork_adj(1, 1, 3, 1, 2), [8, 8, 9, 10, 4, 4, 5, 6, 3], Fraction(201, 100)),
        ("H(1,1;4;1,2)", double_fork_adj(1, 1, 4, 1, 2), [7, 7, 8, 9, 10, 4, 4, 5, 6, 3], Fraction(201, 100)),
    ]

    expected_rq = {
        "K_{1,5}": (400, 180),
        "T(1,1,1,2)": (456, 220),
        "T(2,2,3)": (594, 294),
        "T(1,3,4)": (650, 323),
        "T(1,2,6)": (285730, 142396),
        "H(1,1;1;1,2)": (616, 301),
        "H(1,1;2;1,2)": (742, 364),
        "H(1,1;3;1,2)": (836, 411),
        "H(1,1;4;1,2)": (902, 445),
    }

    for name, adj, vec, target in obstructions:
        num, den, rq = rayleigh_exact(adj, vec)
        assert (num, den) == expected_rq[name], f"Mismatch for {name}: {(num, den)}"
        assert rq > target, f"Rayleigh bound failed for {name}: {rq} <= {target}"

    # Exact characteristic polynomial of T(1, 2, 6)
    A10 = spider_adj([1, 2, 6])
    p10 = charpoly_faddeev_exact(A10)
    assert p10 == [1, 0, -9, 0, 27, 0, -31, 0, 12, 0, -1], f"Unexpected p10: {p10}"

    # Verify p10(305/152) < 0 and all Taylor coefficients of p10(201/100 + y) > 0
    val_lo = poly_eval_frac(p10, Fraction(305, 152))
    assert val_lo < 0, f"Expected p10(305/152) < 0, got {val_lo}"
    shifted = poly_shift_coeffs(p10, Fraction(201, 100))
    assert len(shifted) == 11
    assert all(c > 0 for c in shifted), f"Expected all positive Taylor coeffs at 201/100: {shifted}"

    # Verify Lehmer polynomial identity:
    # t^5 * p10(sqrt(t) + 1/sqrt(t)) = sum_{m=0}^5 c_{2m} * t^m * (t^2 + 2t + 1)^{5-m}
    # Since p10(x) = x^10 - 9 x^8 + 27 x^6 - 31 x^4 + 12 x^2 - 1 and x^2 = (t+1)^2 / t
    even_coeffs = [1, -9, 27, -31, 12, -1]
    base_q = [1, 2, 1]  # (1 + t)^2
    lehmer = [0] * 11
    for m, cm in enumerate(even_coeffs):
        term = poly_pow_int(base_q, 5 - m)
        for j, tj in enumerate(term):
            lehmer[j + m] += cm * tj
    expected_lehmer = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    assert lehmer == expected_lehmer, f"Lehmer mismatch: {lehmer}"

    # Verify beta_0 = sqrt(2 + sqrt(5)) > 37/18 = 2 + 1/18:
    # (37/18)^2 - 2 = (1369 - 648)/324 = 721/324, and 721^2 = 519841 < 524880 = 5 * 324^2
    assert 37 * 37 - 2 * 18 * 18 == 721
    assert 721 * 721 == 519841
    assert 5 * 324 * 324 == 524880
    assert 721 * 721 < 5 * 324 * 324
    print("CHECK 1 PASS: 9 obstructions, p10 charpoly, Lehmer identity, Budan-Fourier, beta_0 > 37/18.")


def verify_smith_and_star_bounds():
    """Verify exact closed forms for S_P(k), S_C(k), Q_P(k), C_n vs P_n, and star crossover."""
    for k in range(2, 80):
        sp_val = sum(((j + 1) // 2) ** 2 for j in range(1, k + 1))
        sc_odd = sum((j // 2) ** 2 for j in range(2, k + 1))
        sc_even = sum((2 * ((j + 1) // 4)) ** 2 for j in range(3, k + 1))
        qp_val = sum(((j + 1) // 2) ** 4 for j in range(1, k + 1))

        # Exact closed form for S_P(k)
        if k % 2 == 0:
            assert 12 * sp_val == k * (k + 1) * (k + 2)
        else:
            assert 12 * sp_val == (k + 1) * (k * k + 2 * k + 3)

        # Universal upper bounds on S_P(k) and Q_P(k)
        assert 12 * sp_val <= k * (k + 1) * (k + 3)
        assert 4 * sp_val <= k ** 3
        assert 2 * qp_val <= k ** 5

        # Exact difference S_P(k) - S_{C,odd}(k) = ceil(k/2)^2 >= k^2/4
        assert sp_val - sc_odd == ((k + 1) // 2) ** 2
        assert 4 * (sp_val - sc_odd) >= k * k

        # Exact lower bound S_P(k) - S_{C,even}(k) >= k^2/8
        assert 8 * (sp_val - sc_even) >= k * k

        # Verify algebraic C_n vs P_n inequality at n = 6 * k^2 (using pi^2 < 10)
        n = 6 * k * k
        lhs_odd = Fraction(sp_val, (n + 1) ** 2) - Fraction(sc_odd, n * n)
        lhs_even = Fraction(sp_val, (n + 1) ** 2) - Fraction(sc_even, n * n)
        rhs = Fraction(10 * qp_val, 12 * (n + 1) ** 4)
        assert lhs_odd > rhs and lhs_even > rhs

        # Verify D_n and Dtilde_n term-by-term angle inequalities at n = 2*k + 2
        n_dn = 2 * k + 2
        for j in range(1, k + 1):
            r = (j + 1) // 2
            assert Fraction(2 * r - 1, 2 * n_dn - 2) < Fraction(r, n_dn + 1)
            assert Fraction(r, n_dn + 1) < Fraction(1, 2)
        for j in range(3, k + 1):
            r = (j + 1) // 2 - 1
            assert Fraction(r, n_dn - 3) < Fraction(r + 1, n_dn + 1)
            assert Fraction(r + 1, n_dn + 1) < Fraction(1, 2)

    # Verify star crossover shifted quartics (using pi^2 < 987/100):
    # (A) n = k^2 - 1, all k >= 4:
    # Q1(k) = 2400*k^4 - 987*k*(k^3 + 3*k^2 + 5*k + 3) = 1413*k^4 - 2961*k^3 - 4935*k^2 - 2961*k
    q1 = [1413, -2961, -4935, -2961, 0]
    q1_shift = poly_shift_coeffs(q1, Fraction(4))
    assert all(c > 0 for c in q1_shift), f"Q1(4+t) not all positive: {q1_shift}"
    assert [int(c) for c in q1_shift] == [81420, 177159, 95181, 19647, 1413]

    # (B) n = k^2, k = 14, 15 directly and k >= 16 via shifted quartic:
    # k = 14: S_P(14) = 280, check 987 * 14 * 280 < 100 * 197^2
    assert 987 * 14 * 280 == 3869040 < 3880900 == 100 * 197 * 197
    # k = 15: S_P(15) = 344, check 987 * 15 * 344 < 100 * 226^2
    assert 987 * 15 * 344 == 5092920 < 5107600 == 100 * 226 * 226
    # k >= 16: Q2(k) = 1200*(k^2+1)^2 - 987*k*(k^3+3*k^2+5*k+3)
    #                = 213*k^4 - 2961*k^3 - 2535*k^2 - 2961*k + 1200
    q2 = [213, -2961, -2535, -2961, 1200]
    q2_shift = poly_shift_coeffs(q2, Fraction(16))
    assert all(c > 0 for c in q2_shift), f"Q2(16+t) not all positive: {q2_shift}"
    assert [int(c) for c in q2_shift] == [1135776, 1131663, 182505, 10671, 213]

    # Verify k = 3, n = 7 star vs path: ||S_7||_[3] = 2*sqrt(6), ||P_7||_[3] = 4*cos(pi/8) + 2*cos(pi/4)
    # Using cos(pi/8) = sqrt(2 + sqrt(2))/2 and cos(pi/4) = sqrt(2)/2:
    # Need 2*sqrt(2 + sqrt(2)) + sqrt(2) > 2*sqrt(6) <=> 16*sqrt(6) > 25 <=> 1536 > 625!
    assert 256 * 6 == 1536 > 625 == 25 * 25

    # Exact rational interval certification using 3141592/1000000 < pi < 3141593/1000000
    # and alternating Taylor series bounds for cos(x) on [0, pi/2]:
    #   cos_lo(x) = 1 - x^2/2 + x^4/24 - x^6/720
    #   cos_hi(x) = 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320
    pi_lo = Fraction(3141592, 1000000)
    pi_hi = Fraction(3141593, 1000000)

    def cos_interval(theta_lo, theta_hi):
        # Since cos is decreasing on [0, pi/2], cos(theta_hi) <= cos(theta) <= cos(theta_lo)
        assert Fraction(0) <= theta_lo <= theta_hi <= pi_hi / 2
        x = theta_hi
        x2 = x * x
        lo = 1 - x2 / 2 + (x2 * x2) / 24 - (x2 * x2 * x2) / 720
        y = theta_lo
        y2 = y * y
        hi = 1 - y2 / 2 + (y2 * y2) / 24 - (y2 * y2 * y2) / 720 + (y2 * y2 * y2 * y2) / 40320
        assert lo <= hi
        return lo, hi

    def pn_kyfan_interval(n, k):
        # All singular values of P_n are 2*cos(r*pi/(n+1)) each with mult 2 for 1 <= r <= n//2
        # (and 0 if n is odd)
        sv_lo = []
        sv_hi = []
        for r in range(1, n // 2 + 1):
            t_lo = Fraction(r, n + 1) * pi_lo
            t_hi = Fraction(r, n + 1) * pi_hi
            c_lo, c_hi = cos_interval(t_lo, t_hi)
            sv_lo.extend([2 * c_lo, 2 * c_lo])
            sv_hi.extend([2 * c_hi, 2 * c_hi])
        if n % 2 == 1:
            sv_lo.append(Fraction(0))
            sv_hi.append(Fraction(0))
        # Already sorted in descending order since r increases from 1 to n//2
        return sum(sv_lo[:k], Fraction(0)), sum(sv_hi[:k], Fraction(0))

    # (C) Certify k = 3 for n in {4, 5, 6, 7} (<) and n in {8, 9} (>)
    for n in [4, 5, 6, 7]:
        p_lo, _ = pn_kyfan_interval(n, 3)
        assert p_lo * p_lo > 4 * (n - 1), f"Failed k=3, n={n}"
    for n in [8, 9]:
        _, p_hi = pn_kyfan_interval(n, 3)
        assert p_hi * p_hi < 4 * (n - 1), f"Failed k=3, n={n}"

    # (D) Certify 4 <= k <= 9 and k <= n <= 2*k - 1: ||S_n||_[k] < ||P_n||_[k]
    for k in range(4, 10):
        for n in range(k, 2 * k):
            p_lo, _ = pn_kyfan_interval(n, k)
            assert p_lo * p_lo > 4 * (n - 1), f"Failed small-n star crossover at k={k}, n={n}"

    # (E) Certify 4 <= k <= 13 at n = k^2: ||S_{k^2}||_[k] > ||P_{k^2}||_[k]
    for k in range(4, 14):
        _, p_hi = pn_kyfan_interval(k * k, k)
        assert p_hi * p_hi < 4 * (k * k - 1), f"Failed k^2 reversal at k={k}"

    print("CHECK 2 PASS: Smith families, C_n vs P_n algebraic chain, and exact star crossovers.")


def verify_moore_and_tree_max():
    """Verify Moore bound, Problem 3.35 k=3 Diophantine uniqueness, and sqrt Taylor bound."""
    # 1. Moore bound: 1 + Delta * sum_{i=0}^{D-1} (Delta-1)^i <= (Delta+1)^D for Delta >= 3, D >= 1
    for Delta in range(3, 30):
        moore = 1
        term = Delta
        for D in range(1, 12):
            moore += term
            assert moore <= (Delta + 1) ** D
            term *= (Delta - 1)

    # 2. Problem 3.35 k=3 Diophantine uniqueness:
    # (i) Double star D(d1, d2), d1 >= d2 >= 1: 25*d1*d2 = 4*(d1+d2+1)^2
    # Equivalent to (3*u - 8)*(3*v - 8) = 100 where u = 4*d1 - d2, v = 4*d2 - d1.
    # Exhaustive check of all integer divisor pairs of 100:
    sols_double_star = []
    for a in range(-100, 101):
        if a == 0 or 100 % a != 0:
            continue
        b = 100 // a
        if (a + 8) % 3 != 0 or (b + 8) % 3 != 0:
            continue
        u = (a + 8) // 3
        v = (b + 8) // 3
        if (4 * u + v) % 15 != 0 or (u + 4 * v) % 15 != 0:
            continue
        d1 = (4 * u + v) // 15
        d2 = (u + 4 * v) // 15
        if d1 >= 1 and d2 >= 1:
            assert 25 * d1 * d2 == 4 * (d1 + d2 + 1) ** 2
            sols_double_star.append((d1, d2))
    assert sols_double_star == [(2, 2)], f"Unexpected double star solutions: {sols_double_star}"

    # Verify exact charpoly of D(2, 2): x^6 - 5*x^4 + 4*x^2 = x^2*(x^2 - 4)*(x^2 - 1)
    # Edges: hub 0 connected to hub 1, leaves 2,3 to 0, leaves 4,5 to 1
    A_D22 = make_adj(6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
    p_D22 = charpoly_faddeev_exact(A_D22)
    assert p_D22 == [1, 0, -5, 0, 4, 0, 0], f"Unexpected D(2,2) charpoly: {p_D22}"

    # (ii) Subdivided star S(2; d1, d2), a = d1+1 >= 2, b = d2+1 >= 2: 25*(a*b - 1) = 4*(a+b)^2
    # Equivalent to (4*a - b)*(4*b - a) = 25.
    sols_sub_star = []
    for x in range(-25, 26):
        if x == 0 or 25 % x != 0:
            continue
        y = 25 // x
        if (4 * x + y) % 15 != 0 or (x + 4 * y) % 15 != 0:
            continue
        a = (4 * x + y) // 15
        b = (x + 4 * y) // 15
        if a >= 1 and b >= 1:
            assert 25 * (a * b - 1) == 4 * (a + b) ** 2
            sols_sub_star.append((a, b))
    assert sols_sub_star == [], f"Unexpected subdivided star solutions: {sols_sub_star}"

    # 3. Elementary sqrt lower bound identity:
    # 16*(1 + t) - (4 + 2*t - t^2)^2 = t^2 * (4 + 4*t - t^2)
    # Check exact polynomial identity at 5 points (degree 4) and sign on [-1/2, 1/2]:
    for num in range(-10, 11):
        t = Fraction(num, 20)
        lhs = 16 * (1 + t) - (4 + 2 * t - t * t) ** 2
        rhs = (t * t) * (4 + 4 * t - t * t)
        assert lhs == rhs
        assert 4 + 4 * t - t * t >= Fraction(7, 4)

    # 4. Exact Frobenius variance identity for Q(m; d_1, ..., d_m):
    # M = diag(w_1..w_m) + A(P_m), sum w_i = n - 1, w_i in {q, q+1}, r0 = (n-1) % m:
    # ||M - bar_mu I||_F^2 = 2*(m - 1) + r0*(m - r0)/m
    for m in range(2, 10):
        for r0 in range(m):
            n = 1 + 10 * m + r0
            q = (n - 1) // m
            bar_mu = Fraction(n - 1, m)
            w = [q + (1 if i < r0 else 0) for i in range(m)]
            diag_var = sum((Fraction(wi) - bar_mu) ** 2 for wi in w)
            offdiag_var = Fraction(2 * (m - 1))
            total_var = diag_var + offdiag_var
            expected = Fraction(2 * (m - 1)) + Fraction(r0 * (m - r0), m)
            assert total_var == expected
            assert total_var <= Fraction(2 * (m - 1)) + Fraction(m, 4)

    # 5. Verify L(k) threshold arithmetic: 190/3 < 64
    assert Fraction(190, 3) < 64
    print("CHECK 3 PASS: Moore bound, k=3 Diophantine uniqueness, sqrt identity, Q(m) variance.")


def isqrt_exact(n: int) -> int:
    """Exact integer square root using pure integer Newton iteration (zero float)."""
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            assert x * x <= n < (x + 1) * (x + 1)
            return x
        x = y


def verify_r2_upgrades():
    # 1. Exact Smith-boundary eigenvectors (A v = 2 v) for Lemma 2.1
    def check_eig2(A, v):
        n = len(A)
        assert len(v) == n
        for i in range(n):
            av_i = sum(A[i][j] * v[j] for j in range(n))
            assert av_i == 2 * v[i], f"Eigenvector failed at vertex {i}: {av_i} != {2 * v[i]}"

    # K_{1,4}
    check_eig2(make_adj(5, [(0, 1), (0, 2), (0, 3), (0, 4)]), [2, 1, 1, 1, 1])
    # Dtilde_s for s = 6..12
    for s in range(6, 13):
        p_len = s - 4
        edges = [(i, i + 1) for i in range(p_len - 1)]
        edges += [(0, p_len), (0, p_len + 1), (p_len - 1, p_len + 2), (p_len - 1, p_len + 3)]
        v = [2] * p_len + [1, 1, 1, 1]
        check_eig2(make_adj(s, edges), v)
    # T(2,2,2), T(1,3,3), T(1,2,5)
    check_eig2(spider_adj([2, 2, 2]), [3, 2, 1, 2, 1, 2, 1])
    check_eig2(spider_adj([1, 3, 3]), [4, 2, 3, 2, 1, 3, 2, 1])
    check_eig2(spider_adj([1, 2, 5]), [6, 3, 4, 2, 5, 4, 3, 2, 1])

    # 2. E_6 = T(1,2,2) Rayleigh certificate and cos(pi/9) < cos(1/3) < 19/20
    A_e6 = spider_adj([1, 2, 2])
    v_e6 = [4, 2, 3, 2, 3, 2]
    num_e6, den_e6, rq_e6 = rayleigh_exact(A_e6, v_e6)
    assert (num_e6, den_e6) == (88, 46)
    assert rq_e6 == Fraction(44, 23) > Fraction(19, 10)
    cos_third_ub = Fraction(1) - Fraction(1, 18) + Fraction(1, 24 * 81)
    assert cos_third_ub == Fraction(1837, 1944) < Fraction(19, 20)
    assert 20 * 1837 == 36740 < 36936 == 19 * 1944

    # 3. Polynomial threshold N_0(k) > max(10, 6*k^2, 2*k+2) for k = 2..100
    for k in range(2, 101):
        L = isqrt_exact(64 * k * (k + 1) * (k + 3))
        assert L >= 43
        N0 = (k - 1) * (L + 1) * ((k * k - 1) + (k * k - 2) ** 2 * L) + 1
        assert N0 > max(10, 6 * k * k, 2 * k + 2)

    # 4. Shifted Lagrange quartic for k = t + 6 (u = t + 7 >= 7)
    lagrange_coeffs = [1360769, 3132500, 1288504, 191296, 9604]
    for t in range(10):
        u = t + 7
        lhs = (98 * u * u - 154 * u - 121) ** 2 - 8 * (u - 2) * (77 * u) ** 2
        rhs = sum(lagrange_coeffs[j] * (t ** j) for j in range(5))
        assert lhs == rhs and lhs > 0

    # 5. Exact Machin pi bounds + alternating Taylor cos bounds certifying all 19 Table 2 entries
    def arctan_inv_interval(inv_x, terms):
        x = Fraction(1, inv_x)
        x2 = x * x
        s = Fraction(0)
        p = x
        s_prev = Fraction(0)
        for j in range(terms):
            term = p / (2 * j + 1)
            if j % 2 == 0:
                s += term
            else:
                s -= term
            if j == terms - 2:
                s_prev = s
            p *= x2
        return (s if s < s_prev else s_prev), (s if s > s_prev else s_prev)

    a5_lo, a5_hi = arctan_inv_interval(5, 22)
    a239_lo, a239_hi = arctan_inv_interval(239, 10)
    pi_lo_m = 16 * a5_lo - 4 * a239_hi
    pi_hi_m = 16 * a5_hi - 4 * a239_lo
    assert pi_lo_m < pi_hi_m

    def cos_taylor_interval(theta_lo, theta_hi, terms=12):
        def cos_pt(x):
            x2 = x * x
            s = Fraction(0)
            term = Fraction(1)
            s_prev = Fraction(0)
            for j in range(terms):
                if j % 2 == 0:
                    s += term
                else:
                    s -= term
                if j == terms - 2:
                    s_prev = s
                term = term * x2 / ((2 * j + 1) * (2 * j + 2))
            return (s if s < s_prev else s_prev), (s if s > s_prev else s_prev)
        return cos_pt(theta_hi)[0], cos_pt(theta_lo)[1]

    def path_kf_exact_interval(k, n):
        lo = Fraction(0)
        hi = Fraction(0)
        for j in range(1, k + 1):
            r = (j + 1) // 2
            if 2 * r > n + 1:
                continue
            c_lo, c_hi = cos_taylor_interval(Fraction(r, n + 1) * pi_lo_m, Fraction(r, n + 1) * pi_hi_m)
            lo += 2 * c_lo
            hi += 2 * c_hi
        return lo, hi

    table2_certs = [
        (3, 4, 3854101, ">"), (3, 5, 4464101, ">"), (3, 6, 4850855, ">"),
        (3, 7, 5109731, ">"), (3, 8, 5290860, "<"),
        (4, 6, 6097834, ">"), (4, 7, 6523945, ">"),
        (5, 8, 7822948, ">"), (5, 9, 8215864, ">"),
        (4, 16, 7661782, "<"), (5, 25, 9724636, "<"), (6, 36, 11798986, "<"),
        (7, 49, 13826882, "<"), (8, 64, 15860162, "<"), (9, 81, 17875475, "<"),
        (10, 100, 19893727, "<"), (11, 121, 21903307, "<"),
        (12, 144, 23914649, "<"), (13, 169, 25921179, "<"),
    ]
    scale = 10 ** 6
    for k, n, q, direction in table2_certs:
        lo, hi = path_kf_exact_interval(k, n)
        cert = Fraction(q, scale)
        rhs2 = 4 * (n - 1)
        if direction == ">":
            assert cert <= lo, f"Table 2 lo bound invalid at {(k, n)}"
            assert q * q > rhs2 * (scale * scale)
        else:
            assert cert >= hi, f"Table 2 hi bound invalid at {(k, n)}"
            assert q * q < rhs2 * (scale * scale)

    # 6. Problem 3.35(e): k=4 threshold 400*(n-1) > 3189 (n >= 9) and k=3 finite cases n=6..10
    assert 400 * 8 == 3200 > 3189
    assert 128 * 10 == 1280 > 1225
    for num, rad in [(173, 3), (244, 6), (412, 17), (141, 2), (316, 10), (538, 29), (360, 13)]:
        assert num * num < rad * 10000
    assert 6 * 173 + 8 * 244 == 2990 > 2840
    assert 3 * 412 + 16 * 141 == 3492 > 3340
    assert 6 * 244 + 8 * 316 == 3992 > 3840
    assert 3 * 538 + 8 * 360 == 4494 > 4340
    print("CHECK 4 PASS: Smith eigenvectors, E6 cert, polynomial N0(k), Lagrange quartic, Table 2, k=3,4 bounds.")


def main():
    verify_obstructions_and_lehmer()
    verify_smith_and_star_bounds()
    verify_moore_and_tree_max()
    verify_r2_upgrades()
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
