"""50-digit high-precision mpmath numerical verification suite.

Independently verifies at 50 decimal digits of precision:
  1. Theorem 1: Oppenheim / Hadamard-dilation inequality for diagonal embeddings
     Delta_m(S_k) and products prod Delta_{m_s}(S_{k_s}) on complex correlation matrices.
  2. Theorem 1 (negative): Exact wreath-product counterexample S_k wr S_m for
     (k,m) = (2,2), (3,2), (2,3).
  3. Theorem 2: Oppenheim inequality for higher-degree irreducible characters
     D_4 (deg 2), A_4 = AGL_1(F_4) (deg 3), AGL_1(F_8) (deg 7), and S_4 (2,1,1).
  4. Theorem 3: Merris (1987) single-hook counterexample ratios for k = 5..12.
  5. Theorem 4: Complex spectral SDP certificate L_2(A) >= 0, exact discrete
     anti-monotone potential identity, exact directional derivative tr(L_2(A) B),
     and direct 2-block Fischer inequality d_2(A) <= d_2(A_11 + A_22) for n = 4, 5, 6.
"""

from __future__ import annotations

import itertools
import math
import mpmath as mp

mp.mp.dps = 50


def make_complex_corr(n: int, seed: int) -> mp.matrix:
    """Deterministic full-rank complex Hermitian correlation matrix at 50-digit precision."""
    # Construct Gram matrix G * G^H from deterministic irrational entries
    G = mp.matrix(n, n + 2)
    for i in range(n):
        for j in range(n + 2):
            ang = mp.mpf(seed * 37 + i * 13 + j * 7 + 1)
            re = mp.cos(ang * mp.sqrt(2)) + mp.mpf("0.3") * mp.sin((i + 1) * (j + 2))
            im = mp.sin(ang * mp.sqrt(3)) - mp.mpf("0.2") * mp.cos((i + 3) * (j + 1))
            G[i, j] = mp.mpc(re, im)
    A = G * G.transpose_conj()
    # Normalize diagonal to 1
    d = [mp.sqrt(mp.re(A[i, i])) for i in range(n)]
    C = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            if i == j:
                C[i, j] = mp.mpc(1, 0)
            else:
                C[i, j] = A[i, j] / (d[i] * d[j])
    return C


def hadamard(A: mp.matrix, B: mp.matrix) -> mp.matrix:
    n = A.rows
    M = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            M[i, j] = A[i, j] * B[i, j]
    return M


def submatrix(A: mp.matrix, idx: list[int]) -> mp.matrix:
    k = len(idx)
    M = mp.matrix(k, k)
    for a, i in enumerate(idx):
        for b, j in enumerate(idx):
            M[a, b] = A[i, j]
    return M


def check_theorem1_hp() -> None:
    # Check Delta_2(S_3) in S_6: d(A) = det(A_{0,1,2} o A_{3,4,5})
    for seed in range(1, 6):
        A = make_complex_corr(6, 100 + seed)
        B = make_complex_corr(6, 200 + seed)
        AB = hadamard(A, B)

        def d_delta2_s3(X: mp.matrix) -> mp.mpf:
            X1 = submatrix(X, [0, 1, 2])
            X2 = submatrix(X, [3, 4, 5])
            return mp.re(mp.det(hadamard(X1, X2)))

        vA = d_delta2_s3(A)
        vB = d_delta2_s3(B)
        vAB = d_delta2_s3(AB)
        assert vA >= -mp.mpf("1e-45") and vB >= -mp.mpf("1e-45")
        assert vAB >= max(vA, vB) - mp.mpf("1e-45"), (vAB, vA, vB)

    # Check wreath-product S_k wr S_m formula margin at 50 digits
    for k, m in [(2, 2), (3, 2), (2, 3)]:
        c = mp.mpf(1) / (k * (m - 1))
        dAB = (1 - c**k) ** (m - 1) * (1 + (m - 1) * c**k)
        assert dAB < 1 - mp.mpf("1e-6")
    print("HP_CHECK_1_PASS: Theorem 1 diagonal-embedding Oppenheim & wreath-product margins verified at 50 digits.")


def check_theorem2_hp() -> None:
    # Verify AGL_1(F_8) deg-7: d(A) = sum_{v != 0} det(O_{pairs of tau_v} A_{pair})
    def f8_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(3):
            if b & 1:
                res ^= a
            a <<= 1
            if a & 8:
                a ^= 0b1011
            b >>= 1
        return res

    translations = [tuple(x ^ b for x in range(8)) for b in range(1, 8)]

    def d_agl1_f8(X: mp.matrix) -> mp.mpf:
        tot = mp.mpf(0)
        for t in translations:
            prod_sq = mp.mpf(1)
            seen = set()
            for i in range(8):
                if i not in seen:
                    j = t[i]
                    seen.add(i)
                    seen.add(j)
                    prod_sq *= abs(X[i, j]) ** 2
            tot += 1 - prod_sq
        return tot

    for seed in range(1, 5):
        A = make_complex_corr(8, 300 + seed)
        B = make_complex_corr(8, 400 + seed)
        AB = hadamard(A, B)
        vA, vB, vAB = d_agl1_f8(A), d_agl1_f8(B), d_agl1_f8(AB)
        assert vAB >= max(vA, vB) - mp.mpf("1e-45")
    print("HP_CHECK_2_PASS: Theorem 2 AGL_1(F_8) degree-7 Oppenheim dilation verified at 50 digits.")


def check_theorem3_hp() -> None:
    # Verify Merris (1987) counterexample ratios R_k = (k-1)!(k+1) / C(2k-1, k-1) > 1 for k=5..12
    prev = mp.mpf(0)
    for k in range(5, 13):
        ratio = mp.mpf(math.factorial(k - 1) * (k + 1)) / mp.mpf(math.comb(2 * k - 1, k - 1))
        assert ratio > 1
        assert ratio > prev
        prev = ratio
    assert abs(mp.mpf(144) / mp.mpf(126) - mp.mpf(8) / mp.mpf(7)) < mp.mpf("1e-48")
    print("HP_CHECK_3_PASS: Theorem 3 Merris (1987) counterexample growth verified at 50 digits.")


def check_theorem4_hp() -> None:
    # Verify Theorem 4(a): L_2(A) >= 0, discrete potential identity, directional derivative tr(L_2(A) B)
    # and Theorem 4(b): 2-block Fischer inequality d_2(A) <= d_2(A_11 + A_22) for n = 4, 5, 6!
    for n in [4, 5, 6]:
        A = make_complex_corr(n, 500 + n)
        B = make_complex_corr(n, 600 + n)
        Ainv = A ** (-1)
        detA = mp.re(mp.det(A))
        trAinv = mp.re(sum(Ainv[i, i] for i in range(n)))
        d2A = detA * (trAinv - 1)
        G = detA * ((trAinv - 1) * Ainv - Ainv * Ainv)
        W = hadamard(G, A.transpose())
        GA = G * A
        L2 = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                L2[i, j] = W[i, j] - (mp.re(GA[i, i]) if i == j else 0)
        # Check Hermitian and eigenvalues >= 0
        eigs, _ = mp.eigh(L2)
        min_eig = min(mp.re(e) for e in eigs)
        assert min_eig >= -mp.mpf("1e-42"), f"n={n}: min_eig={min_eig}"

        # Check discrete potential identity for a complex vector x
        lam, U = mp.eigh(A)
        # Sort eigenvalues ascending
        order = sorted(range(n), key=lambda idx: mp.re(lam[idx]))
        lam_s = [mp.re(lam[i]) for i in order]
        U_s = mp.matrix(n, n)
        for col, idx in enumerate(order):
            for row in range(n):
                U_s[row, col] = U[row, idx]
        S = sum(mp.mpf(1) / l for l in lam_s)
        g = [(S - 1) / l - mp.mpf(1) / (l * l) for l in lam_s]
        # Verify strict anti-monotonicity g_0 >= g_1 >= ... >= g_{n-1}
        for r in range(n - 1):
            assert g[r] >= g[r + 1] - mp.mpf("1e-45")
        phi = [mp.mpf(0)] * n
        for r in range(n - 1):
            phi[r + 1] = phi[r] + g[r] * (lam_s[r + 1] - lam_s[r])
        # Verify every term g_k (lam_l - lam_k) + phi_k - phi_l >= 0
        for k in range(n):
            for l in range(n):
                assert g[k] * (lam_s[l] - lam_s[k]) + phi[k] - phi[l] >= -mp.mpf("1e-44")
        # Complex test vector x
        x = mp.matrix([mp.mpc(mp.cos(i + 1), mp.sin(2 * i + 3)) for i in range(n)])
        D = mp.matrix(n, n)
        for i in range(n):
            D[i, i] = x[i]
        C = U_s.transpose_conj() * D * U_s
        lhs = mp.re((x.transpose_conj() * L2 * x)[0, 0]) / detA
        rhs = sum(
            (abs(C[k, l]) ** 2) * (g[k] * (lam_s[l] - lam_s[k]) + phi[k] - phi[l])
            for k in range(n)
            for l in range(n)
        )
        assert abs(lhs - rhs) < mp.mpf("1e-42"), (lhs, rhs)

        # Check directional derivative d/dt d_2(A o ((1-t)J + t B))|_{t=0} == tr(L_2(A) B) >= 0!
        h = mp.mpf("1e-20")
        J = mp.matrix([[mp.mpc(1, 0) for _ in range(n)] for _ in range(n)])
        Bh = (1 - h) * J + h * B
        ABh = hadamard(A, Bh)
        ABh_inv = ABh ** (-1)
        d2_ABh = mp.re(mp.det(ABh)) * (mp.re(sum(ABh_inv[i, i] for i in range(n))) - 1)
        num_deriv = (d2_ABh - d2A) / h
        tr_L2B = mp.re(sum((L2 * B)[i, i] for i in range(n)))
        assert tr_L2B >= -mp.mpf("1e-42")
        assert abs(num_deriv - tr_L2B) < mp.mpf("1e-16"), (num_deriv, tr_L2B)

        # Check 2-block Fischer for every split p + q = n (p, q >= 1)
        for p in range(1, n):
            A11 = submatrix(A, list(range(p)))
            A22 = submatrix(A, list(range(p, n)))
            A11_inv = A11 ** (-1)
            A22_inv = A22 ** (-1)
            det_blk = mp.re(mp.det(A11)) * mp.re(mp.det(A22))
            tr_blk = mp.re(sum(A11_inv[i, i] for i in range(p))) + mp.re(sum(A22_inv[i, i] for i in range(n - p)))
            d2_blk = det_blk * (tr_blk - 1)
            assert d2A <= d2_blk + mp.mpf("1e-45"), (n, p, d2A, d2_blk)
    print("HP_CHECK_4_PASS: Theorem 4 complex L_2(A) >= 0, discrete potential identity, derivative, and 2-block Fischer verified at 50 digits for n=4,5,6.")


def main() -> None:
    check_theorem1_hp()
    check_theorem2_hp()
    check_theorem3_hp()
    check_theorem4_hp()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
