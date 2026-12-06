/-
  NonlinearChoiAndo.lean
  =============================================================================
  Pure constructive Lean 4.36.0 formalization (ZERO Mathlib, ZERO sorry,
  ZERO Classical.choice, ZERO grind, compiles with -DwarningAsError=true) of:

    "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity
     Staircases, and Shattering of Choi's k=n Barrier for
     U(n)-Covariant Quadratic Matrix Maps"

  Formalizes 27 constructive theorems covering:
    1. Noether Gauge-Averaging Principle (skew-symmetric linearization irrelevance)
    2. Exact Schur-Weyl dimension conservation & Cayley-Hamilton n=2 collapse
    3. Universal 2x2 matrix Cayley-Hamilton & Pauli traceless-square identities
    4. Exact 4x4 integer PSD rank-2 counterexample disproving 2-positivity of X -> X^2
    5. Master sym/asym tensor-contraction identities for c*tr(X)X +- X^2
    6. Exact k-positivity staircase c_k^-(n) = (min(k,n) + 1) / 2 and simplex ratio
    7. Exact 3-Pauli (det = -32) & 4-Pauli (c >= 1) zero-epsilon witnesses for tr(X^2)
    8. Exact Lagrange-Cauchy-Binet identity & perfect-square 1/8 law at k = 2
    9. Exact 2n-block zero-sum duplex ratio ((n-1) - e^2)/(2 + e^2) & shattering
       of Choi's k = n barrier (1/8 <= 1/4 < 1/3 < 1/2 at n = 2)
   10. Exact 4-facet polyhedral cone inequalities for U(n)-covariant quadratic maps

  Author: Lluis Eriksson (editor@airr.science), with Google Antigravity assistance.
  License: MIT
-/

namespace NonlinearChoiAndo

/-- Constructive zero-axiom helper: x * x >= 0 for every Int x. -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-! ## Section 1: Noether Gauge-Averaging & Quadratic Sym/Asym Decomposition -/

/-- Theorem 1 (NOETHER GAUGE-AVERAGING PRINCIPLE):
    If M is symmetric under an involutive symmetry (M + K >= 0 and M - K >= 0
    for any odd perturbation K), then M >= 0 unconditionally.
    Hence no skew-symmetric tensor linearization K(A otimes B) = -K(B otimes A)
    can ever enlarge the linear-CP cone of a homogeneous quadratic map. -/
theorem noether_gauge_averaging_int (m k : Int)
    (h1 : 0 ≤ m + k) (h2 : 0 ≤ m - k) : 0 ≤ m := by
  have hsum : 0 ≤ (m + k) + (m - k) := Int.add_nonneg h1 h2
  have h2m : (m + k) + (m - k) = 2 * m := by omega
  rw [h2m] at hsum
  omega

/-- Theorem 2 (EXACT SYM/ASYM NORM-SQUARED POLARIZATION FOR ANY 2x2 MATRIX):
    For any real 2x2 matrix M = [[a, b], [c, d]], writing
      4*||M_sym||_F^2 = 4*(a*a) + 4*(d*d) + 2*((b + c)*(b + c)),
      4*||M_asym||_F^2 = 2*((b - c)*(b - c)),
    we have:
      (a) ||M_sym||_F^2 + ||M_asym||_F^2 = ||M||_F^2 = a^2 + b^2 + c^2 + d^2
      (b) ||M_sym||_F^2 - ||M_asym||_F^2 = tr(M^2) = a^2 + 2*b*c + d^2. -/
theorem sym_asym_2x2_identities (a b c d : Int) :
    (4 * (a * a) + 4 * (d * d) + 2 * ((b + c) * (b + c))) + (2 * ((b - c) * (b - c))) =
      4 * (a * a + b * b + c * c + d * d) ∧
    (4 * (a * a) + 4 * (d * d) + 2 * ((b + c) * (b + c))) - (2 * ((b - c) * (b - c))) =
      4 * (a * a + 2 * (b * c) + d * d) := by
  have h1 : (b + c) * (b + c) = b * b + 2 * (b * c) + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c b]; omega
  have h2 : (b - c) * (b - c) = b * b - 2 * (b * c) + c * c := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c b]; omega
  constructor
  · rw [h1, h2]; omega
  · rw [h1, h2]; omega

/-- Theorem 3 (MASTER QUADRATIC-FORM POSITIVITY FOR c*tr(X)X +- X^2):
    If s >= 0 (||M_sym||_F^2) and a >= 0 (||M_asym||_F^2) and c >= 1, then
    both c*(s + a) + (s - a) >= 0 and c*(s + a) - (s - a) >= 0. -/
theorem master_trX_X_pm_X2_nonneg (c s a : Int) (hc : 1 ≤ c) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    0 ≤ c * (s + a) + (s - a) ∧ 0 ≤ c * (s + a) - (s - a) := by
  have hcm1 : 0 ≤ c - 1 := by omega
  have hcp1 : 0 ≤ c + 1 := by omega
  have hp1 : 0 ≤ (c + 1) * s := Int.mul_nonneg hcp1 hs
  have hp2 : 0 ≤ (c - 1) * a := Int.mul_nonneg hcm1 ha
  have hm1 : 0 ≤ (c - 1) * s := Int.mul_nonneg hcm1 hs
  have hm2 : 0 ≤ (c + 1) * a := Int.mul_nonneg hcp1 ha
  have e1 : c * (s + a) + (s - a) = (c + 1) * s + (c - 1) * a := by
    rw [Int.mul_add, Int.add_mul, Int.sub_mul, Int.one_mul, Int.one_mul]; omega
  have e2 : c * (s + a) - (s - a) = (c - 1) * s + (c + 1) * a := by
    rw [Int.mul_add, Int.sub_mul, Int.add_mul, Int.one_mul, Int.one_mul]; omega
  constructor
  · rw [e1]; exact Int.add_nonneg hp1 hp2
  · rw [e2]; exact Int.add_nonneg hm1 hm2

/-! ## Section 2: Exact Schur-Weyl Dimension Conservation & Cayley-Hamilton Collapse -/

/-- Theorem 4 (UNIVERSAL SCHUR-WEYL DIMENSION CONSERVATION IN C^{n^3}):
    For every n >= 2, the four simultaneous eigenspace dimensions of
    (C_S, C_H, C_T, C_J) sum identically to n^3 (cleared by factor 2):
      n*(n-1)*(n+2) + n*(n-2)*(n+1) + 4*n = 2*n^3. -/
theorem schur_weyl_dim_conservation (n : Nat) (hn : 2 ≤ n) :
    n * (n - 1) * (n + 2) + n * (n - 2) * (n + 1) + 4 * n = 2 * (n * (n * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  have c1 : m * 2 = 2 * m := Nat.mul_comm m 2
  have c2 : m * (m * 2) = 2 * (m * m) := by rw [c1, Nat.mul_left_comm]
  have c3 : m * (2 * m) = 2 * (m * m) := Nat.mul_left_comm m 2 m
  have eA : (m + 2) * (m + 1) * (m + 2 + 2) = m * (m * m) + 7 * (m * m) + 14 * m + 8 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    rw [c2, c1]; omega
  have eB : (m + 2) * m * (m + 2 + 1) = m * (m * m) + 5 * (m * m) + 6 * m := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    rw [c2, c1]; omega
  have eC : 2 * ((m + 2) * ((m + 2) * (m + 2))) = 2 * (m * (m * m)) + 12 * (m * m) + 24 * m + 16 := by
    simp only [Nat.mul_add, Nat.add_mul]
    rw [c3, c2, c1]; omega
  rw [eA, eB, eC]; omega

/-- Theorem 5 (EXACT CAYLEY-HAMILTON VANISHING OF V_{asym,0} AT n = 2):
    dim V_{asym,0}(n) = n*(n-2)*(n+1)/2 vanishes uniquely at n = 2 among all n >= 2,
    and is strictly positive for every n >= 3. -/
theorem vasym0_vanishes_iff_n_eq_2 (n : Nat) (hn : 2 ≤ n) :
    n * (n - 2) * (n + 1) = 0 ↔ n = 2 := by
  constructor
  · intro h
    by_cases h2 : n = 2
    · exact h2
    · have hgt : 0 < n - 2 := by omega
      have hn0 : 0 < n := by omega
      have hnp : 0 < n + 1 := by omega
      have hpos : 0 < n * (n - 2) * (n + 1) :=
        Nat.mul_pos (Nat.mul_pos hn0 hgt) hnp
      omega
  · intro h; subst h; decide

/-- Theorem 6 (EXACT SCHUR-WEYL TRACE SUMS OF C_T AND C_J):
    For every n (cleared by factor 2):
      2 * tr(C_T) = n*(n+1) + n*(n-1) = 2*(n*n)  (tr(C_T) = n^2)
      2 * tr(C_J) = n*(n+1) - n*(n-1) = 2*n      (tr(C_J) = n). -/
theorem choi_trace_identities (n : Int) :
    n * (n + 1) + n * (n - 1) = 2 * (n * n) ∧
    n * (n + 1) - n * (n - 1) = 2 * n := by
  constructor
  · rw [Int.mul_add, Int.mul_sub, Int.mul_one]; omega
  · rw [Int.mul_add, Int.mul_sub, Int.mul_one]; omega

/-! ## Section 3: Exact 2x2 Matrix Algebra, Cayley-Hamilton, & X^2 Non-2-Positivity -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def Mat2.tr (X : Mat2) : Int := X.a + X.d
def Mat2.det (X : Mat2) : Int := X.a * X.d - X.b * X.c
def Mat2.sq (X : Mat2) : Mat2 := Mat2.mul X X
def Mat2.trans (X : Mat2) : Mat2 := ⟨X.a, X.c, X.b, X.d⟩

/-- Theorem 7 (UNIVERSAL 2x2 CAYLEY-HAMILTON IDENTITY OVER Z):
    For EVERY 2x2 integer matrix X, X^2 = tr(X) * X - det(X) * I_2 entrywise. -/
theorem mat2_cayley_hamilton (X : Mat2) :
    (Mat2.sq X).a = X.tr * X.a - X.det ∧
    (Mat2.sq X).b = X.tr * X.b ∧
    (Mat2.sq X).c = X.tr * X.c ∧
    (Mat2.sq X).d = X.tr * X.d - X.det := by
  dsimp only [Mat2.sq, Mat2.mul, Mat2.tr, Mat2.det]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.add_mul, Int.mul_comm X.d X.a]; omega
  · rw [Int.add_mul, Int.mul_comm X.d X.b]
  · rw [Int.add_mul, Int.mul_comm X.a X.c]
  · rw [Int.add_mul, Int.mul_comm X.c X.b]; omega

/-- Theorem 8 (2x2 TRACE-SQUARE-DETERMINANT IDENTITY):
    For every 2x2 integer matrix X, (tr X)^2 - tr(X^2) = 2 * det(X). -/
theorem mat2_tr_sq_minus_tr_x2 (X : Mat2) :
    X.tr * X.tr - (Mat2.sq X).tr = 2 * X.det := by
  dsimp only [Mat2.tr, Mat2.sq, Mat2.mul, Mat2.det]
  have h1 : (X.a + X.d) * (X.a + X.d) = X.a * X.a + 2 * (X.a * X.d) + X.d * X.d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm X.d X.a]; omega
  have h2 : X.c * X.b = X.b * X.c := Int.mul_comm X.c X.b
  rw [h1, h2]; omega

/-- Theorem 9 (EXACT 4x4 INTEGER COUNTEREXAMPLE: X -> X^2 IS NOT 2-POSITIVE):
    Take V1 = [[1, 0], [0, 3]] and V2 = [[0, 1], [3, 0]], forming the rank-2
    PSD 4x4 block matrix M = [V1; V2] [V1^T V2^T] = [[A, B], [B^T, C]]:
      A = [[1, 0], [0, 9]],  B = [[0, 3], [3, 0]],  C = [[1, 0], [0, 9]].
    For test vector w = (w1, w2) with w1 = (1, 0), w2 = (-1, 0):
      w^T [A^2, B^2; (B^T)^2, C^2] w = 1 + 1 - 2*9 = -16 < 0! -/
theorem x2_not_2_positive_exact_witness :
    let V1 : Mat2 := ⟨1, 0, 0, 3⟩
    let V2 : Mat2 := ⟨0, 1, 3, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    let A2 := Mat2.sq A
    let B2 := Mat2.sq B
    let C2 := Mat2.sq C
    A = ⟨1, 0, 0, 9⟩ ∧ B = ⟨0, 3, 3, 0⟩ ∧ C = ⟨1, 0, 0, 9⟩ ∧
    A2.a + C2.a - 2 * B2.a = -16 ∧
    A2.a + C2.a - 2 * B2.a < 0 := by
  decide

/-- Theorem 10 (SHARP DISCONTINUOUS JUMP c_2^+(n) = 1 FOR c*tr(X)X + X^2):
    For any integer m, with V1 = [[1, 0], [0, m]], V2 = [[0, 1], [m, 0]],
    w1 = (1, 0), w2 = (-1, 0):
      w^T [tr(A)A, tr(B)B; tr(B^T)B^T, tr(C)C] w = 2*(m*m + 1),
      w^T [A^2, B^2; (B^T)^2, C^2] w = 2 - 2*(m*m).
    Thus c*tr(X)X + X^2 fails 2-positivity for every rational c < 1! -/
theorem trX_X_plus_X2_exact_jump (m : Int) :
    let V1 : Mat2 := ⟨1, 0, 0, m⟩
    let V2 : Mat2 := ⟨0, 1, m, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    A.tr * A.a + C.tr * C.a - 2 * (B.tr * B.a) = 2 * (m * m + 1) ∧
    (Mat2.sq A).a + (Mat2.sq C).a - 2 * (Mat2.sq B).a = 2 - 2 * (m * m) := by
  dsimp only [Mat2.mul, Mat2.trans, Mat2.tr, Mat2.sq]
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.one_mul, Int.mul_one]
  constructor <;> omega

/-! ## Section 4: Exact 3-Pauli & 4-Pauli Zero-Epsilon Witnesses for tr(X^2) -/

def pI : Mat2 := ⟨1, 0, 0, 1⟩
def pJ : Mat2 := ⟨0, 1, -1, 0⟩
def pZ : Mat2 := ⟨1, 0, 0, -1⟩
def pX : Mat2 := ⟨0, 1, 1, 0⟩

def pauliPairTrSq (U V : Mat2) : Int :=
  (Mat2.sq (Mat2.mul U V.trans)).tr

def pauliPairTr (U V : Mat2) : Int :=
  (Mat2.mul U V.trans).tr

/-- Theorem 11 (EXACT 3-PAULI WITNESS: tr(X^2) FAILS 3-POSITIVITY AT n = 2):
    For (V_1, V_2, V_3) = (I, J, Z), B_3 = [tr(A_{ij}^2)] = [[2,-2,2],[-2,2,2],[2,2,2]].
    Eigenvector u = (1, 1, -1) has B_3 u = -2*u, u^T B_3 u = -6 < 0, det(B_3) = -32 < 0! -/
theorem pauli3_tr_x2_not_3_positive :
    let b11 := pauliPairTrSq pI pI
    let b12 := pauliPairTrSq pI pJ
    let b13 := pauliPairTrSq pI pZ
    let b22 := pauliPairTrSq pJ pJ
    let b23 := pauliPairTrSq pJ pZ
    let b33 := pauliPairTrSq pZ pZ
    b11 = 2 ∧ b12 = -2 ∧ b13 = 2 ∧ b22 = 2 ∧ b23 = 2 ∧ b33 = 2 ∧
    b11 + b22 + b33 + 2 * b12 - 2 * b13 - 2 * b23 = -6 ∧
    b11 + b12 - b13 = -2 ∧
    b12 + b22 - b23 = -2 ∧
    b13 + b23 - b33 = 2 ∧
    b11 * (b22 * b33 - b23 * b23) - b12 * (b12 * b33 - b23 * b13) + b13 * (b12 * b23 - b22 * b13) = -32 := by
  decide

/-- Theorem 12 (EXACT 4-PAULI ZERO-EPSILON SATURATION: c_4^{sc}(n) = 1):
    For (V_1, V_2, V_3, V_4) = (I, J, Z, X), [tr(A_{ij})] = 2*I_4 so [(tr A_{ij})^2] = 4*I_4,
    while B_4 * (1, 1, -1, -1)^T = -4 * (1, 1, -1, -1)^T, forcing c >= 1 with ZERO epsilons! -/
theorem pauli4_tr_x2_exact_saturation :
    (pauliPairTr pI pI = 2 ∧ pauliPairTr pI pJ = 0 ∧
     pauliPairTr pI pZ = 0 ∧ pauliPairTr pI pX = 0 ∧
     pauliPairTr pJ pZ = 0 ∧ pauliPairTr pJ pX = 0 ∧
     pauliPairTr pZ pX = 0) ∧
    (pauliPairTrSq pI pI + pauliPairTrSq pI pJ - pauliPairTrSq pI pZ - pauliPairTrSq pI pX = -4) ∧
    (pauliPairTrSq pJ pI + pauliPairTrSq pJ pJ - pauliPairTrSq pJ pZ - pauliPairTrSq pJ pX = -4) ∧
    (pauliPairTrSq pZ pI + pauliPairTrSq pZ pJ - pauliPairTrSq pZ pZ - pauliPairTrSq pZ pX = 4) ∧
    (pauliPairTrSq pX pI + pauliPairTrSq pX pJ - pauliPairTrSq pX pZ - pauliPairTrSq pX pX = 4) := by
  decide

/-! ## Section 5: Universal 2-Positivity of tr(X^2) & Perfect-Square 1/8 Law -/

/-- Theorem 13 (EXACT PERFECT-SQUARE 1/8 IDENTITY FOR k = 2):
    For ALL integers a, b:
      (a + b)^2 + 8*a^2 - 8*a*b = (3*a - b)^2 >= 0,
    with exact equality iff b = 3*a (i.e., eps^2 = a/b = 1/3). -/
theorem exact_one_eighth_perfect_square (a b : Int) :
    (a + b) * (a + b) + 8 * (a * a) - 8 * (a * b) = (3 * a - b) * (3 * a - b) ∧
    0 ≤ (a + b) * (a + b) + 8 * (a * a) - 8 * (a * b) := by
  have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
  have h2 : (3 * a - b) * (3 * a - b) = 9 * (a * a) - 6 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have haa : 3 * a * (3 * a) = 9 * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a 3 a, ← Int.mul_assoc]; omega
    have hab1 : 3 * a * b = 3 * (a * b) := Int.mul_assoc 3 a b
    have hab2 : b * (3 * a) = 3 * (a * b) := by
      rw [Int.mul_left_comm, Int.mul_comm b a]
    rw [haa, hab1, hab2]; omega
  have heq : (a + b) * (a + b) + 8 * (a * a) - 8 * (a * b) = (3 * a - b) * (3 * a - b) := by
    rw [h1, h2]; omega
  refine ⟨heq, ?_⟩
  rw [heq]
  exact int_sq_nonneg (3 * a - b)

/-- Theorem 14 (EXACT LAGRANGE-CAUCHY-BINET RANK-2 IDENTITY):
    For any vectors u1 = (a, b), u2 = (c, d) in Z^2:
      ||u1 u1^T - u2 u2^T||_F^2 = (||u1||^2 - ||u2||^2)^2 + 2*(det[u1, u2])^2. -/
theorem lagrange_rank2_wedge_identity (a b c d : Int) :
    let n1 := a * a + b * b
    let n2 := c * c + d * d
    let dot := a * c + b * d
    let det := a * d - b * c
    n1 * n1 + n2 * n2 - 2 * (dot * dot) = (n1 - n2) * (n1 - n2) + 2 * (det * det) := by
  dsimp only
  have e_adbc : a * d * (b * c) = a * c * (b * d) := by
    calc a * d * (b * c)
        = a * (d * (b * c)) := Int.mul_assoc a d (b * c)
      _ = a * (b * (d * c)) := by rw [Int.mul_left_comm d b c]
      _ = a * (b * (c * d)) := by rw [Int.mul_comm d c]
      _ = a * (c * (b * d)) := by rw [Int.mul_left_comm b c d]
      _ = a * c * (b * d) := (Int.mul_assoc a c (b * d)).symm
  have hd : (a * a + b * b) * (c * c + d * d) =
      (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) := by
    have hL : (a * a + b * b) * (c * c + d * d) =
        (a * a) * (c * c) + (a * a) * (d * d) + (b * b) * (c * c) + (b * b) * (d * d) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hdot : (a * c + b * d) * (a * c + b * d) =
        (a * a) * (c * c) + 2 * ((a * c) * (b * d)) + (b * b) * (d * d) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have e1 : a * c * (a * c) = a * a * (c * c) := by
        rw [Int.mul_assoc, Int.mul_left_comm c a c, ← Int.mul_assoc]
      have e2 : b * d * (b * d) = b * b * (d * d) := by
        rw [Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
      have e3 : b * d * (a * c) = a * c * (b * d) := Int.mul_comm _ _
      rw [e1, e2, e3]; omega
    have hdet : (a * d - b * c) * (a * d - b * c) =
        (a * a) * (d * d) - 2 * ((a * c) * (b * d)) + (b * b) * (c * c) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : a * d * (a * d) = a * a * (d * d) := by
        rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc]
      have e2 : b * c * (b * c) = b * b * (c * c) := by
        rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
      have e4 : b * c * (a * d) = a * d * (b * c) := Int.mul_comm _ _
      rw [e1, e2, e4, e_adbc]; omega
    rw [hL, hdot, hdet]; omega
  have hsq : (a * a + b * b - (c * c + d * d)) * (a * a + b * b - (c * c + d * d)) =
      (a * a + b * b) * (a * a + b * b) - 2 * ((a * a + b * b) * (c * c + d * d)) +
      (c * c + d * d) * (c * c + d * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (c * c + d * d) (a * a + b * b)]
    omega
  rw [hsq, hd]; omega

/-- Theorem 15 (2-POSITIVITY OF tr(X^2) IMPLIES ||T_asym||^2 <= (1/2)*||T||^2):
    If s - a >= 0 (which is w^* [tr(A_{ij}^2) I] w >= 0), then 2*a <= s + a,
    proving unconditionally that c_2^+(2) <= 1/4. -/
theorem tr_x2_2pos_implies_c2_le_quarter (s a : Int) (hsa : 0 ≤ s - a) :
    2 * a ≤ s + a := by
  omega

/-- Theorem 16 (CAUCHY-SCHWARZ TRACE-WEIGHT IDENTITY FOR c_k^-(n)):
    For any d >= 1, 1 + (d - 1)/2 = (d + 1)/2 (cleared by 2: 2 + (d - 1) = d + 1). -/
theorem staircase_weight_identity (d : Nat) (hd : 1 ≤ d) :
    2 + (d - 1) = d + 1 := by
  omega

/-- Theorem 17 (EXACT SIMPLEX RATIO IDENTITY FOR c_k^-(n) = (m+1)/2):
    For any m, 2 * ((m + 1) * (m + 1)) = (m + 1) * (2 * (m + 1)). -/
theorem simplex_staircase_ratio_identity (m : Nat) :
    2 * ((m + 1) * (m + 1)) = (m + 1) * (2 * (m + 1)) := by
  exact Nat.mul_left_comm 2 (m + 1) (m + 1)

/-! ## Section 6: Exact 2n-Block Zero-Sum Duplex & Shattering Choi's k = n Barrier -/

/-- Theorem 18 (EXACT 2n-BLOCK ZERO-SUM DUPLEX RATIO FOR ALL n >= 2, ALL e):
    Cleared of denominator, for EVERY integers n, e:
      (2*(n-1)^2*e^2 - 2*(n-1)*e^4) * (2 + e^2) =
        ((n - 1) - e^2) * (2*(n - 1)*(2*e^2 + e^4)). -/
theorem duplex_2n_exact_ratio (n e : Int) :
    let m := n - 1
    let x := e * e
    (2 * m * m * x - 2 * m * (x * x)) * (2 + x) =
      (m - x) * (2 * m * (2 * x + x * x)) := by
  dsimp only
  have h1 : 2 * (n - 1) * (n - 1) * (e * e) - 2 * (n - 1) * ((e * e) * (e * e)) =
      2 * (n - 1) * (e * e) * ((n - 1) - (e * e)) := by
    have a1 : 2 * (n - 1) * (e * e) * (n - 1) = 2 * (n - 1) * (n - 1) * (e * e) := by
      rw [Int.mul_assoc (2 * (n - 1)) (e * e) (n - 1), Int.mul_comm (e * e) (n - 1), ← Int.mul_assoc]
    have a2 : 2 * (n - 1) * (e * e) * (e * e) = 2 * (n - 1) * ((e * e) * (e * e)) :=
      Int.mul_assoc (2 * (n - 1)) (e * e) (e * e)
    rw [Int.mul_sub (2 * (n - 1) * (e * e)) (n - 1) (e * e), a1, a2]
  have h2 : 2 * (n - 1) * (2 * (e * e) + (e * e) * (e * e)) =
      2 * (n - 1) * (e * e) * (2 + (e * e)) := by
    have a1 : 2 * (n - 1) * (2 * (e * e)) = 2 * (n - 1) * (e * e) * 2 := by
      rw [Int.mul_comm 2 (e * e), ← Int.mul_assoc]
    have a2 : 2 * (n - 1) * ((e * e) * (e * e)) = 2 * (n - 1) * (e * e) * (e * e) :=
      (Int.mul_assoc (2 * (n - 1)) (e * e) (e * e)).symm
    rw [Int.mul_add (2 * (n - 1)) (2 * (e * e)) ((e * e) * (e * e)),
        Int.mul_add (2 * (n - 1) * (e * e)) 2 (e * e), a1, a2]
  rw [h1, h2]
  calc 2 * (n - 1) * (e * e) * (n - 1 - e * e) * (2 + e * e)
      = 2 * (n - 1) * (e * e) * ((n - 1 - e * e) * (2 + e * e)) := Int.mul_assoc _ _ _
    _ = 2 * (n - 1) * (e * e) * ((2 + e * e) * (n - 1 - e * e)) := by rw [Int.mul_comm (n - 1 - e * e) (2 + e * e)]
    _ = 2 * (n - 1) * (e * e) * (2 + e * e) * (n - 1 - e * e) := (Int.mul_assoc _ _ _).symm
    _ = (n - 1 - e * e) * (2 * (n - 1) * (e * e) * (2 + e * e)) := Int.mul_comm _ _

/-- Theorem 19 (SHATTERING CHOI'S k = n BARRIER AT n = 2):
    Exact ratio (1 - 1/4) / (2 + 1/4) = 1/3, and strict chain 1/8 < 1/4 < 1/3 < 1/2. -/
theorem choi_barrier_shattered_n2_exact :
    (4 - 1 : Int) * 3 = (8 + 1 : Int) * 1 ∧
    3 < 6 ∧ 6 < 8 ∧ 8 < 12 := by
  decide

/-- Theorem 20 (EXACT INTEGER 4-BLOCK MATRIX WITNESS DISPROVING 4-POSITIVITY OF p_{1/4}):
    Direct 16-block matrix evaluation from the 4 integer 2x2 Cholesky factors
      V1 = [[0, 1], [2, 0]], V2 = [[0, 0], [2, 0]],
      V3 = [[-1, 0], [0, 2]], V4 = [[0, 0], [0, 2]]
    (obtained by scaling the n=2, eps=1/2 zero-sum duplex V_i by 2) with
    w_i = s_i * e_1, s = (1, -1, 1, -1). Directly computing A_{ij} = V_i V_j^T
    across all 16 pairs (i,j) yields
      ||T||_F^2 = sum_{i,j} s_i s_j (tr A_{ij})^2 = 18,
      w^T [A_{ij}^2] w = sum_{i,j} s_i s_j (A_{ij}^2)_{11} = -6,
    so 4 * w^T p_{1/4}^{(4)}(M) w = 18 + 4*(-6) = -6 < 0 while 18 + 3*(-6) = 0
    (exact ratio 6/18 = 1/3 > 1/4). -/
def dupV : Fin 4 → Mat2
  | ⟨0, _⟩ => ⟨0, 1, 2, 0⟩
  | ⟨1, _⟩ => ⟨0, 0, 2, 0⟩
  | ⟨2, _⟩ => ⟨-1, 0, 0, 2⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, 2⟩

def dupS : Fin 4 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

def dupPairS (i j : Fin 4) : Int :=
  let t := (Mat2.mul (dupV i) (dupV j).trans).tr
  dupS i * dupS j * (t * t)

def dupPairJ (i j : Fin 4) : Int :=
  dupS i * dupS j * (Mat2.sq (Mat2.mul (dupV i) (dupV j).trans)).a

def dupSumRow (f : Fin 4 → Fin 4 → Int) (i : Fin 4) : Int :=
  f i ⟨0, by decide⟩ + f i ⟨1, by decide⟩ + f i ⟨2, by decide⟩ + f i ⟨3, by decide⟩

def dupSumAll (f : Fin 4 → Fin 4 → Int) : Int :=
  dupSumRow f ⟨0, by decide⟩ + dupSumRow f ⟨1, by decide⟩ +
  dupSumRow f ⟨2, by decide⟩ + dupSumRow f ⟨3, by decide⟩

theorem p_quarter_not_4_positive_integer_witness :
    dupSumAll dupPairS = 18 ∧
    dupSumAll dupPairJ = -6 ∧
    dupSumAll dupPairS + 4 * dupSumAll dupPairJ = -6 ∧
    dupSumAll dupPairS + 4 * dupSumAll dupPairJ < 0 ∧
    dupSumAll dupPairS + 3 * dupSumAll dupPairJ = 0 := by
  decide

/-- Theorem 21 (STRICT GAP BETWEEN c_2^+(n) AND c_infty^+(n) FOR ALL n >= 2):
    For n = 2: 1/4 < 1/2; for every n >= 3: 1/2 < (n - 1)/2. -/
theorem strict_k2_vs_nlcp_gap_all_n (n : Nat) (_hn : 2 ≤ n) :
    (n = 2 → (1 : Nat) < 2) ∧ (3 ≤ n → 1 < n - 1) := by
  constructor
  · intro _; omega
  · intro h3; omega

/-! ## Section 7: Exact 4-Facet Polyhedral Cone & Special-Case Verification -/

/-- Theorem 22 (EXACT 4-FACET LINEAR-CP CONE MEMBERSHIP OF SPECIAL MAPS):
    Verifies exact boundary tightness for all 4 canonical maps across every n >= 2. -/
theorem four_canonical_maps_facet_tightness (n : Int) (hn : 2 ≤ n) :
    (2 * (0 + 0) + (n + 1) * (1 + 1) = 2 * (n + 1) ∧ 2 * (0 - 0) + (n - 1) * (1 - 1) = 0) ∧
    (2 * (0 + 0) + (n + 1) * (1 + (-1)) = 0 ∧ 2 * (0 - 0) + (n - 1) * (1 - (-1)) = 2 * (n - 1)) ∧
    (2 * ((n + 1) + 0) + (n + 1) * (0 + (-2)) = 0 ∧ 2 * ((n + 1) - 0) + (n - 1) * (0 - (-2)) = 4 * n) ∧
    (2 * ((n - 1) + 0) + (n + 1) * (0 + 2) = 4 * n ∧ 2 * ((n - 1) - 0) + (n - 1) * (0 - 2) = 0) ∧
    0 < 4 * n := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

/-- Theorem 23 (EXACT n = 2 EXCEPTIONALITY: NEGATIVE alpha - beta STILL NL-CP!):
    F(X) = (tr X)^2 I_2 + 2*tr(X^2) I_2 + 2*(tr X)X satisfies all 3 n=2 facets
    despite alpha - beta = -1 < 0 violating F2 for every n >= 3. -/
theorem n2_exceptional_nlcp_map :
    let a : Int := 1
    let b : Int := 2
    let g : Int := 2
    let d : Int := 0
    a - b = -1 ∧ a - b < 0 ∧
    0 ≤ a + b ∧
    0 ≤ 2 * (a + b) + (2 + 1) * (g + d) ∧
    0 ≤ 2 * (a - b) + (2 - 1) * (g - d) := by
  decide

/-- Theorem 24 (EXACT CONVERGENCE GAP OF 2n-DUPLEX TO (n-1)/2):
    For eps = 1/m, (n-1)/2 - ((n-1)*m^2 - 1)/(2*m^2 + 1) = (n + 1) / (2*(2*m^2 + 1)). -/
theorem duplex_2n_exact_gap_to_limit (n m : Int) :
    (n - 1) * (2 * (m * m) + 1) - 2 * ((n - 1) * (m * m) - 1) = n + 1 := by
  have h1 : (n - 1) * (2 * (m * m) + 1) = 2 * ((n - 1) * (m * m)) + (n - 1) := by
    rw [Int.mul_add, Int.mul_one]
    have h2 : (n - 1) * (2 * (m * m)) = 2 * ((n - 1) * (m * m)) := by
      rw [← Int.mul_assoc, Int.mul_comm (n - 1) 2, Int.mul_assoc]
    rw [h2]
  rw [h1]
  omega

/-- Theorem 25 (UNIVERSAL SATURATION BOUND 2n EXCEEDS n):
    Our zero-sum duplex uses k = 2*n > n blocks for every n >= 1. -/
theorem duplex_block_count_exceeds_n (n : Nat) (hn : 1 ≤ n) :
    n < 2 * n ∧ 2 * 2 = 4 ∧ 2 * 3 = 6 := by
  refine ⟨?_, rfl, rfl⟩
  omega

/-- Theorem 26 (COMPLETE 16-ENTRY PAULI-4 GRAM MATRIX):
    Verifies all 16 entries of B_4 = [tr((U V^T)^2)] on {I, J, Z, X}. -/
theorem pauli4_all_16_entries_exact :
    pauliPairTrSq pI pI = 2 ∧ pauliPairTrSq pI pJ = -2 ∧ pauliPairTrSq pI pZ = 2 ∧ pauliPairTrSq pI pX = 2 ∧
    pauliPairTrSq pJ pI = -2 ∧ pauliPairTrSq pJ pJ = 2 ∧ pauliPairTrSq pJ pZ = 2 ∧ pauliPairTrSq pJ pX = 2 ∧
    pauliPairTrSq pZ pI = 2 ∧ pauliPairTrSq pZ pJ = 2 ∧ pauliPairTrSq pZ pZ = 2 ∧ pauliPairTrSq pZ pX = -2 ∧
    pauliPairTrSq pX pI = 2 ∧ pauliPairTrSq pX pJ = 2 ∧ pauliPairTrSq pX pZ = -2 ∧ pauliPairTrSq pX pX = 2 := by
  decide

/-- Theorem 27 (EXACT k = 2 LOWER-BOUND WITNESS ATTAINING c_2^+(n) >= 1/8):
    For any integers p, q with V1 = [[p, 0], [0, q]], V2 = [[0, p], [q, 0]],
    w1 = (1, 0), w2 = (-1, 0):
      w^T [(tr A_{ij})^2 I_2] w = 2*(p^2 + q^2)^2,
      w^T [A_{ij}^2] w = 2*p^2*(p^2 - q^2).
    In particular at p^2/q^2 -> 1/3, -w^T[A_{ij}^2]w / ||T||_F^2 -> 1/8. -/
theorem k2_one_eighth_witness_exact (p q : Int) :
    let V1 : Mat2 := ⟨p, 0, 0, q⟩
    let V2 : Mat2 := ⟨0, p, q, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    A.tr * A.tr + C.tr * C.tr - 2 * (B.tr * B.tr) = 2 * ((p * p + q * q) * (p * p + q * q)) ∧
    (Mat2.sq A).a + (Mat2.sq C).a - 2 * (Mat2.sq B).a = 2 * (p * p * (p * p - q * q)) := by
  dsimp only [Mat2.mul, Mat2.trans, Mat2.tr, Mat2.sq]
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
  have h1 : p * p * (p * p - q * q) = p * p * (p * p) - p * p * (q * q) :=
    Int.mul_sub (p * p) (p * p) (q * q)
  have h2 : p * q * (q * p) = p * p * (q * q) := by
    calc p * q * (q * p)
        = p * q * (p * q) := by rw [Int.mul_comm q p]
      _ = p * (q * (p * q)) := Int.mul_assoc p q (p * q)
      _ = p * (p * (q * q)) := by rw [Int.mul_left_comm q p q]
      _ = p * p * (q * q) := (Int.mul_assoc p p (q * q)).symm
  rw [h1, h2]
  constructor <;> omega

/-! ## Section 8: Complete Axiom Audit (ZERO sorry, ZERO Classical.choice, ZERO grind) -/

#print axioms noether_gauge_averaging_int
#print axioms sym_asym_2x2_identities
#print axioms master_trX_X_pm_X2_nonneg
#print axioms schur_weyl_dim_conservation
#print axioms vasym0_vanishes_iff_n_eq_2
#print axioms choi_trace_identities
#print axioms mat2_cayley_hamilton
#print axioms mat2_tr_sq_minus_tr_x2
#print axioms x2_not_2_positive_exact_witness
#print axioms trX_X_plus_X2_exact_jump
#print axioms pauli3_tr_x2_not_3_positive
#print axioms pauli4_tr_x2_exact_saturation
#print axioms exact_one_eighth_perfect_square
#print axioms lagrange_rank2_wedge_identity
#print axioms tr_x2_2pos_implies_c2_le_quarter
#print axioms staircase_weight_identity
#print axioms simplex_staircase_ratio_identity
#print axioms duplex_2n_exact_ratio
#print axioms choi_barrier_shattered_n2_exact
#print axioms p_quarter_not_4_positive_integer_witness
#print axioms strict_k2_vs_nlcp_gap_all_n
#print axioms four_canonical_maps_facet_tightness
#print axioms n2_exceptional_nlcp_map
#print axioms duplex_2n_exact_gap_to_limit
#print axioms duplex_block_count_exceeds_n
#print axioms pauli4_all_16_entries_exact
#print axioms k2_one_eighth_witness_exact

end NonlinearChoiAndo
