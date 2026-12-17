"""Unit and adversarial negative-control test suite (run with pytest -W error)."""

from __future__ import annotations

import math
import pathlib
import sys
from fractions import Fraction

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import check_ast
import verify_zero_float as vzf


def test_ast_zero_float_strict() -> None:
    counts = check_ast.audit_file(ROOT / "verify" / "verify_zero_float.py")
    assert counts == (0, 0, 0)


def test_theorem1_emo_exhaustion_s1_to_s4() -> None:
    expected = {1: (1, 1), 2: (2, 2), 3: (6, 5), 4: (30, 18)}
    for n, (tot, surv) in expected.items():
        subs = vzf.all_subgroups(n)
        assert len(subs) == tot
        got = sum(1 for H in subs if vzf.check_emo(H, n))
        assert got == surv
        for H in subs:
            assert vzf.check_emo(H, n) == vzf.is_prod_diag_Sk(H, n)


def test_adversarial_non_psd_rejected() -> None:
    """Adversarial negative control: non-PSD Hermitian matrix must fail correlation check."""
    bad = [
        [vzf.Qi(1), vzf.Qi(2)],
        [vzf.Qi(2), vzf.Qi(1)],
    ]
    assert not vzf.is_exact_corr_qi(bad)


def test_adversarial_non_hermitian_rejected() -> None:
    """Adversarial negative control: non-Hermitian matrix must fail correlation check."""
    bad = [
        [vzf.Qi(1), vzf.Qi(0, Fraction(1, 2))],
        [vzf.Qi(0, Fraction(1, 2)), vzf.Qi(1)],
    ]
    assert not vzf.is_exact_corr_qi(bad)


def test_adversarial_d4_wreath_fails_dilation() -> None:
    """Adversarial control: D_4 = S_2 wr S_2 satisfies Hadamard upper bound but fails dilation."""
    p_id = (0, 1, 2, 3)
    p_1234 = (1, 2, 3, 0)
    p_13 = (2, 1, 0, 3)
    H = vzf.gen_subgroup([p_1234, p_13], 4)
    rots = {p_id, p_1234, (2, 3, 0, 1), (3, 0, 1, 2)}
    chi = {p: vzf.Qi(1 if p in rots else -1) for p in H}
    A = vzf.edge_mat_qi(
        4,
        [
            (0, 1, vzf.Qi(Fraction(1, 2))),
            (1, 2, vzf.Qi(Fraction(1, 2))),
            (2, 3, vzf.Qi(Fraction(1, 2))),
            (3, 0, vzf.Qi(Fraction(1, 2))),
        ],
    )
    B = vzf.block_mask_qi(4, [[0, 1], [2, 3]])
    assert vzf.is_exact_corr_qi(A) and vzf.is_exact_corr_qi(B)
    assert vzf.d_chi_qi(chi, A) == Fraction(1)
    assert vzf.d_chi_qi(chi, vzf.hadamard_qi(A, B)) == Fraction(15, 16)
    assert vzf.d_chi_qi(chi, vzf.hadamard_qi(A, B)) < vzf.d_chi_qi(chi, A)


def test_adversarial_n3_d2_sharpness_failure() -> None:
    """Adversarial control: n=3 fails both d_2 Hadamard-dilation and L_2(A) >= 0."""
    H = vzf.gen_subgroup([(1, 0, 2), (1, 2, 0)], 3)
    chi = {
        p: vzf.Qi(vzf.perm_sgn(p) * (sum(1 for i, v in enumerate(p) if v == i) - 1))
        for p in H
    }
    A = [
        [vzf.Qi(1), vzf.Qi(Fraction(-1, 2)), vzf.Qi(Fraction(-1, 2))],
        [vzf.Qi(Fraction(-1, 2)), vzf.Qi(1), vzf.Qi(Fraction(-1, 2))],
        [vzf.Qi(Fraction(-1, 2)), vzf.Qi(Fraction(-1, 2)), vzf.Qi(1)],
    ]
    I3 = vzf.id_mat_qi(3)
    assert vzf.is_exact_corr_qi(A)
    assert vzf.d_chi_qi(chi, A) == Fraction(9, 4)
    assert vzf.d_chi_qi(chi, I3) == Fraction(2)
    assert vzf.d_chi_qi(chi, I3) < vzf.d_chi_qi(chi, A)


def test_adversarial_merris_1987_k5_boundary() -> None:
    """Adversarial control: Merris 1987 holds for k=2,3,4 on block masks at n=2k, fails at k>=5."""
    for k in [2, 3, 4]:
        assert math.factorial(k - 1) * (k + 1) <= math.comb(2 * k - 1, k - 1)
    for k in range(5, 25):
        assert math.factorial(k - 1) * (k + 1) > math.comb(2 * k - 1, k - 1)


def test_s3_s4_full_classification() -> None:
    vzf.verify_complete_s3_s4_classification()


def test_agl1_f8_irreducibility() -> None:
    vzf.verify_agl1_f8()


def test_theorem4_rational_checks() -> None:
    vzf.verify_theorem4_rational()
