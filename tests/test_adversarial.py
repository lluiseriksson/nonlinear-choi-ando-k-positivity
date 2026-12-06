#!/usr/bin/env python3
"""
tests/test_adversarial.py
===============================================================================
Adversarial verification suite (>= 64 checks) for:
  "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity
   Staircases, and Shattering of Choi's k=n Barrier for
   U(n)-Covariant Quadratic Matrix Maps"

Author: Lluis Eriksson (editor@airr.science), with Google Antigravity assistance.
License: MIT
"""
from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_nonlinear_choi_ando as v  # noqa: E402

CERT_DIR = ROOT / "certificates"


def load_cert(prefix: str) -> dict:
    matches = sorted(CERT_DIR.glob(f"{prefix}_*.json"))
    assert len(matches) == 1, f"Expected 1 cert for {prefix}, got {matches}"
    return json.loads(matches[0].read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. Certificate Presence, Integrity, and SHA-256 Manifest (18 checks)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_verified_true(cid: str):
    data = load_cert(cid)
    assert data["certificate_id"] == cid
    assert data["verified"] is True


def test_manifest_sha256_all_16_match():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["total_certificates"] == 16
    assert manifest["all_verified"] is True
    for entry in manifest["certificates"]:
        p = CERT_DIR / entry["file"]
        assert p.exists()
        assert hashlib.sha256(p.read_bytes()).hexdigest() == entry["sha256"]
        assert entry["verified"] is True


def test_c16_zero_float_ast_purity():
    c16 = load_cert("C16")
    assert c16["float_literals"] == 0
    assert c16["div_operators"] == 0
    assert c16["pow_operators"] == 0
    assert c16["limit_denominator_calls"] == 0
    assert c16["float_calls"] == 0
    assert c16["forbidden_imports"] == []


# ---------------------------------------------------------------------------
# 2. Schur-Weyl Simultaneous Diagonalization & Commutation (10 checks)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("n", [2, 3, 4])
def test_four_choi_matrices_symmetric_and_commuting(n: int):
    C_S, C_H, C_T, C_J = v.build_four_choi_q(n)
    mats = [C_S, C_H, C_T, C_J]
    for M in mats:
        assert v.q_eq(M, v.q_trans(M))
    for i in range(4):
        for j in range(i + 1, 4):
            assert v.q_eq(v.q_mul(mats[i], mats[j]), v.q_mul(mats[j], mats[i]))


@pytest.mark.parametrize("n,d0,da,dp,dm", [
    (2, 4, 0, 2, 2),
    (3, 15, 6, 3, 3),
    (4, 36, 20, 4, 4),
    (5, 70, 45, 5, 5),
])
def test_schur_weyl_sector_dimensions_formula(n: int, d0: int, da: int, dp: int, dm: int):
    assert n * (n - 1) * (n + 2) == 2 * d0
    assert n * (n - 2) * (n + 1) == 2 * da
    assert d0 + da + dp + dm == n * n * n


def test_n2_exceptional_map_choi_psd_n2_indefinite_n3():
    c03 = load_cert("C03")
    assert c03["n2_choi_psd"] is True
    assert c03["n2_choi_rank"] == 6
    assert c03["n3_choi_psd"] is False


def test_cayley_hamilton_forces_linear_dependence_at_n2():
    # At n=2, (tr X)^2 I - tr(X^2) I = 2*(tr X) X - 2*X^2 identically on Choi matrices!
    C_S, C_H, C_T, C_J = v.build_four_choi_q(2)
    lhs = v.q_sub(C_S, C_H)
    rhs = v.q_scale(Fraction(2, 1), v.q_sub(C_T, C_J))
    assert v.q_eq(lhs, rhs)


def test_cayley_hamilton_fails_linear_dependence_at_n3():
    # At n=3, C_S - C_H != 2*(C_T - C_J) because V_{asym,0} has dimension 6 > 0!
    C_S, C_H, C_T, C_J = v.build_four_choi_q(3)
    lhs = v.q_sub(C_S, C_H)
    rhs = v.q_scale(Fraction(2, 1), v.q_sub(C_T, C_J))
    assert not v.q_eq(lhs, rhs)


# ---------------------------------------------------------------------------
# 3. Noether Gauge-Averaging & Non-Symmetric Perturbations (6 checks)
# ---------------------------------------------------------------------------

def test_noether_gauge_averaging_arbitrary_odd_k():
    c04 = load_cert("C04")
    assert c04["swap_involutive"] is True
    assert c04["four_choi_swap_even"] is True
    assert c04["perturbation_swap_odd"] is True
    assert c04["average_recovers_C_J"] is True
    assert c04["C_J_plus_K_psd"] is False


@pytest.mark.parametrize("scale", [-5, -1, 1, 3, 17])
def test_noether_odd_perturbation_never_makes_C_J_psd(scale: int):
    C_S, C_H, C_T, C_J = v.build_four_choi_q(2)
    K = v.q_zero_mat(8, 8)
    s = Fraction(scale, 1)
    K[2][2], K[4][4] = s, -s
    K[3][3], K[5][5] = -s, s
    is_psd, _, _ = v.q_is_psd_ldl(v.q_add(C_J, K))
    assert is_psd is False


# ---------------------------------------------------------------------------
# 4. Matrix Square X^2 Non-2-Positivity & c*tr(X)X +- X^2 Dichotomy (8 checks)
# ---------------------------------------------------------------------------

def test_x2_not_2_positive_exact_integer_witness():
    c05 = load_cert("C05")
    assert c05["M_psd"] is True
    assert c05["M_rank"] == 2
    assert c05["X2_amplified_psd"] is False
    assert c05["w_quad_form"] == "-16"


@pytest.mark.parametrize("m", [2, 4, 7, 13, 30])
def test_trX_X_plus_X2_fails_below_1(m: int):
    V1 = [[v.ONE, v.ZERO], [v.ZERO, Fraction(m, 1)]]
    V2 = [[v.ZERO, v.ONE], [Fraction(m, 1), v.ZERO]]
    w1 = [v.ONE, v.ZERO]
    w2 = [-v.ONE, v.ZERO]
    c_test = Fraction(m * m - 2, m * m + 1)
    ev = v.eval_block_quad_form([V1, V2], [w1, w2], v.ZERO, v.ZERO, c_test, v.ONE)
    assert ev["total"] < v.ZERO


@pytest.mark.parametrize("n", [2, 3])
def test_trX_X_pm_X2_nlcp_at_c_eq_1(n: int):
    _, _, C_T, C_J = v.build_four_choi_q(n)
    p1, r1, _ = v.q_is_psd_ldl(v.q_add(C_T, C_J))
    p2, r2, _ = v.q_is_psd_ldl(v.q_sub(C_T, C_J))
    assert p1 is True and r1 == n
    assert p2 is True and r2 == n


# ---------------------------------------------------------------------------
# 5. Pauli 3-Block & 4-Block Witnesses for tr(X^2) (8 checks)
# ---------------------------------------------------------------------------

def test_pauli3_witness_breaks_3_positivity():
    c07 = load_cert("C07")
    assert c07["M_psd"] is True
    assert c07["B3_psd"] is False
    assert c07["det_B3"] == "-32"
    assert c07["u_B3_u"] == "-6"
    assert c07["half_S3_plus_B3_psd"] is True


def test_pauli4_witness_zero_epsilon_saturation():
    c08 = load_cert("C08")
    assert c08["M_psd"] is True
    assert c08["u_B4_u"] == "-16"
    assert c08["u_S4_u"] == "16"
    assert c08["S4_plus_B4_psd"] is True
    assert c08["below_1_psd"] is False


@pytest.mark.parametrize("c_num,c_den,expected_psd", [
    (0, 1, False),
    (1, 2, False),
    (9, 10, False),
    (1, 1, True),
    (3, 2, True),
])
def test_pauli4_threshold_sweep(c_num: int, c_den: int, expected_psd: bool):
    ps = v.pauli_mats()
    B4 = v.q_zero_mat(4, 4)
    S4 = v.q_zero_mat(4, 4)
    for i in range(4):
        for j in range(4):
            Aij = v.q_mul(ps[i], v.q_trans(ps[j]))
            trA = v.q_tr(Aij)
            S4[i][j] = trA * trA
            B4[i][j] = v.q_tr(v.q_mul(Aij, Aij))
    c = Fraction(c_num, c_den)
    is_psd, _, _ = v.q_is_psd_ldl(v.q_add(v.q_scale(c, S4), B4))
    assert is_psd is expected_psd


def test_c09_universal_2pos_tr_x2_zero_violations():
    c09 = load_cert("C09")
    assert c09["tested_matrices"] == 110
    assert c09["violations"] == 0
    assert c09["exact_equality_hits"] == 2


# ---------------------------------------------------------------------------
# 6. Exact k-Positivity Staircase c_k^-(n) = (min(k,n)+1)/2 (6 checks)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("n,k,expected_limit", [
    (2, 2, Fraction(3, 2)),
    (3, 2, Fraction(3, 2)),
    (3, 3, Fraction(2, 1)),
    (4, 2, Fraction(3, 2)),
    (4, 3, Fraction(2, 1)),
    (4, 4, Fraction(5, 2)),
])
def test_simplex_staircase_witnesses_approach_exact_limit(n: int, k: int, expected_limit: Fraction):
    c10 = load_cert("C10")
    row = next(r for r in c10["staircase_witnesses"] if r["n"] == n and r["k"] == k)
    assert row["exact_limit"] == v.frac_str(expected_limit)
    gap = Fraction(row["gap_to_limit"])
    assert v.ZERO < gap < Fraction(1, 50)


# ---------------------------------------------------------------------------
# 7. Exact 2n-Block Zero-Sum Duplex & Shattering Choi's k=n Barrier (12 checks)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("n", [2, 3, 4, 5])
@pytest.mark.parametrize("eps", [Fraction(1, 2), Fraction(1, 7)])
def test_duplex_2n_exact_closed_form_ratio(n: int, eps: Fraction):
    V_blocks, w_blocks = v.make_duplex_2n(n, eps)
    assert len(V_blocks) == 2 * n
    ev = v.eval_block_quad_form(V_blocks, w_blocks, v.ZERO, v.ZERO, v.ZERO, v.ZERO)
    ratio = Fraction(-ev["J"].numerator * ev["S"].denominator, ev["J"].denominator * ev["S"].numerator)
    e2 = eps * eps
    num = Fraction(n - 1, 1) - e2
    den = Fraction(2, 1) + e2
    expected = Fraction(num.numerator * den.denominator, num.denominator * den.numerator)
    assert ratio == expected
    assert ratio < Fraction(n - 1, 2)


def test_p_quarter_shatters_choi_k_eq_n_barrier_at_n2():
    # p_{1/4} is 2-positive (c = 1/4 >= c_2^+(2)), yet strictly negative at k = 4, eps = 1/2!
    V_blocks, w_blocks = v.make_duplex_2n(2, Fraction(1, 2))
    ev_quarter = v.eval_block_quad_form(V_blocks, w_blocks, Fraction(1, 4), v.ZERO, v.ZERO, v.ONE)
    ev_third = v.eval_block_quad_form(V_blocks, w_blocks, Fraction(1, 3), v.ZERO, v.ZERO, v.ONE)
    assert ev_quarter["total"] < v.ZERO
    assert ev_third["total"] == v.ZERO


def test_k2_collinear_and_orthogonal_witnesses_approach_one_eighth():
    c11 = load_cert("C11")
    for row in c11["collinear_n2"]:
        assert Fraction(row["ratio"]) < Fraction(1, 8)
    assert Fraction(c11["collinear_n2"][-1]["gap_to_1_8"]) < Fraction(1, 1000000)
    assert Fraction(c11["orthogonal_n3"]["gap_to_1_8"]) < Fraction(1, 1000000)


def test_duplex_f4_facet_simultaneous_ratios():
    # Verify H/S -> -1 and T/S -> (n-1)/2 on the 2n-duplex as eps -> 0 (forces F4 facet!)
    V_blocks, w_blocks = v.make_duplex_2n(3, Fraction(1, 50))
    ev = v.eval_block_quad_form(V_blocks, w_blocks, v.ZERO, v.ZERO, v.ZERO, v.ZERO)
    h_over_s = Fraction(ev["H"].numerator * ev["S"].denominator, ev["H"].denominator * ev["S"].numerator)
    t_over_s = Fraction(ev["T"].numerator * ev["S"].denominator, ev["T"].denominator * ev["S"].numerator)
    assert abs(h_over_s - (-v.ONE)) < Fraction(1, 500)
    assert abs(t_over_s - v.ONE) < Fraction(1, 500)


def test_lean_file_exists_and_clean():
    lean_src = (ROOT / "lean" / "NonlinearChoiAndo.lean").read_text(encoding="utf-8")
    assert "sorry" not in lean_src.replace("ZERO sorry", "")
    assert "grind" not in lean_src.replace("ZERO grind", "")
    assert lean_src.count("#print axioms") >= 26
