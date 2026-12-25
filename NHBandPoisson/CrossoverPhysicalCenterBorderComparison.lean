module

public import NHBandPoisson.CrossoverPhysicalGaugedBorder
public import NHBandPoisson.CrossoverArcWeightedSourceComparison
public import NHBandPoisson.CrossoverPhysicalIdealBounds

/-! At the spectral origin the normalization of the physical border
has a source-independent trace. Thus its ordinary determinant has
dimension-independent continuity in the lifted residual. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "I" => J × P
local notation "M" => Matrix F F ℂ
local notation "D" => Matrix I I ℂ
local notation "A" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "U" => ComplexUnitary F
local notation "X" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

theorem trace_crossoverPhysicalGaugedResidual_left_inverse_at_zero
    (u : J → U) (g h R : J → M) (Z : D)
    (hG : IsUnit (ginibreRingGaugedAugmented g h R u 0).det) :
    ((ginibreRingGaugedAugmented g h R u 0)⁻¹*crossoverPhysicalGaugedResidual u Z).trace = 0 := by
  let G := ginibreRingGaugedAugmented g h R u 0
  let B := G.toBlocks₁₁
  let C := G.toBlocks₂₂
  have hDiag : G = Matrix.fromBlocks B 0 0 C := by
    ext (i | i) (j | j) <;> simp [G, B, C, ginibreRingGaugedAugmented, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
  have hBC : IsUnit B.det ∧ IsUnit C.det := by
    change IsUnit G.det at hG
    rw [hDiag, Matrix.det_fromBlocks_zero₂₁] at hG
    exact ⟨isUnit_of_mul_isUnit_left hG, isUnit_of_mul_isUnit_right hG⟩
  have hInv : G⁻¹ = Matrix.fromBlocks B⁻¹ 0 0 C⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hDiag, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hBC.1, Matrix.mul_nonsing_inv _ hBC.2]
    simp [Matrix.fromBlocks_one]
  change (G⁻¹*crossoverPhysicalGaugedResidual u Z).trace = _
  rw [hInv]
  simp only [crossoverPhysicalGaugedResidual, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, ginibreTrace_fromBlocks, Matrix.trace_zero]

theorem trace_crossoverPhysicalGaugedBorderNormalized_at_zero
    (x : X) (u : J → U) (g h R : J → M) (Z : D)
    (hG : IsUnit (ginibreRingGaugedAugmented g h R u 0).det) :
    (crossoverPhysicalGaugedBorderNormalized x u (ginibreRingGaugedAugmented g h R u 0) Z).trace =
      -(Fintype.card (P ⊕ P) : ℂ) := by
  rw [trace_crossoverPhysicalGaugedBorderNormalized,
    trace_crossoverPhysicalGaugedResidual_left_inverse_at_zero u g h R Z hG,add_zero]

private theorem ginibreComplexFrobeniusSq_crossoverPhysicalGaugedResidual (u : J → U) (Z : D) :
    ginibreComplexFrobeniusSq (crossoverPhysicalGaugedResidual u Z) ≤ 2 * ginibreComplexFrobeniusSq Z := by
  let V := ginibreRingSiteFlavorUnitary u
  have hV : ‖V.val‖ = 1 := CStarRing.norm_coe_unitary V
  have hSandwich : ginibreComplexFrobeniusSq (V.val * Zᴴ * V.valᴴ) ≤ ginibreComplexFrobeniusSq Z := by
    calc
      _ = ginibreComplexFrobeniusSq (V.val * Z * V.valᴴ) := by
        rw [← ginibreComplexFrobeniusSq_adj (V.val * Z * V.valᴴ)]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ginibreComplexFrobeniusSq (V.val * (Z * V.valᴴ)) := by rw [Matrix.mul_assoc]
      _ ≤ ‖V.val‖ ^ 2 * ginibreComplexFrobeniusSq (Z * V.valᴴ) := ginibreComplexFrobeniusSq_mul_le _ _
      _ = ginibreComplexFrobeniusSq (V.val * Zᴴ) := by
        rw [hV, one_pow, one_mul, ← ginibreComplexFrobeniusSq_adj (Z * V.valᴴ),
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ ≤ ‖V.val‖ ^ 2 * ginibreComplexFrobeniusSq Zᴴ := ginibreComplexFrobeniusSq_mul_le _ _
      _ = _ := by rw [hV, one_pow, one_mul, ginibreComplexFrobeniusSq_adj]
  unfold crossoverPhysicalGaugedResidual
  rw [ginibreComplexFrobeniusSq_fromBlocks]
  simp only [ginibreComplexFrobeniusSq, crossoverRectangularFrobeniusSq, V, Matrix.zero_apply, norm_zero,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, Matrix.neg_apply, norm_neg, zero_add, add_zero] at hSandwich ⊢
  linarith

theorem ginibreComplexFrobeniusSq_crossoverPhysicalGaugedBorderNormalized_sub_le
    (x : X) (u : J → U) (G : A) (Z₀ Z₁ : D) :
    let A₀ := crossoverPhysicalGaugedBorderNormalized x u G Z₀
    let A₁ := crossoverPhysicalGaugedBorderNormalized x u G Z₁
    ginibreComplexFrobeniusSq (A₁ - A₀) ≤ ‖G⁻¹‖ ^ 2 * (2 * ginibreComplexFrobeniusSq (Z₁ - Z₀)) := by
  intro A₀ A₁
  have hRes : crossoverPhysicalGaugedResidual u Z₁ - crossoverPhysicalGaugedResidual u Z₀ =
      crossoverPhysicalGaugedResidual u (Z₁ - Z₀) := by
    unfold crossoverPhysicalGaugedResidual
    ext (i | i) (j | j) <;>
      simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, sub_self,
        Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_apply, Matrix.zero_apply]
    abel
  have hSub : A₁ - A₀ = Matrix.fromBlocks 0 0 0 (G⁻¹ * crossoverPhysicalGaugedResidual u (Z₁ - Z₀)) := by
    have hLower := congrArg (G⁻¹ * ·) hRes
    rw [Matrix.mul_sub] at hLower
    ext (i | i) (j | j) <;>
      simp only [A₀, A₁, crossoverPhysicalGaugedBorderNormalized, crossoverTwoSidedBorderNormalized, Matrix.sub_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, sub_self]
    exact congrArg (fun K => K i j) hLower
  rw [hSub, ginibreComplexFrobeniusSq_fromBlocks]
  simp only [ginibreComplexFrobeniusSq, crossoverRectangularFrobeniusSq, Matrix.zero_apply,
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_add]
  exact (ginibreComplexFrobeniusSq_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_crossoverPhysicalGaugedResidual u (Z₁ - Z₀))
      (sq_nonneg _))

theorem det_one_add_crossoverPhysicalGaugedBorderNormalized_at_zero
    (x : X) (u : J → U) (g h R : J → M) (Z : D)
    (hG : IsUnit (ginibreRingGaugedAugmented g h R u 0).det) :
    let A₀ := crossoverPhysicalGaugedBorderNormalized x u (ginibreRingGaugedAugmented g h R u 0) Z
    (1 + A₀).det = Complex.exp (-(Fintype.card (P ⊕ P) : ℂ)) * crossoverFiniteDet₂ A₀ := by
  intro A₀
  have hTr : A₀.trace = -(Fintype.card (P ⊕ P) : ℂ) :=
    trace_crossoverPhysicalGaugedBorderNormalized_at_zero x u g h R Z hG
  rw [crossoverFiniteDet₂, hTr, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

theorem norm_det_crossoverPhysicalGaugedBorderNormalized_sub_le_at_zero (x : X) (u : J → U)
    (g h R : J → M) (Z₀ Z₁ : D) (hG : IsUnit (ginibreRingGaugedAugmented g h R u 0).det) :
    let G := ginibreRingGaugedAugmented g h R u 0
    let A₀ := crossoverPhysicalGaugedBorderNormalized x u G Z₀
    let A₁ := crossoverPhysicalGaugedBorderNormalized x u G Z₁
    ‖(1 + A₁).det - (1 + A₀).det‖ ≤
      Real.exp (2 * (ginibreComplexFrobeniusSq A₀ + ginibreComplexFrobeniusSq A₁) + 1) *
        Real.sqrt (‖G⁻¹‖ ^ 2 * (2 * ginibreComplexFrobeniusSq (Z₁ - Z₀))) := by
  intro G A₀ A₁
  let c := -(Fintype.card (P ⊕ P) : ℂ)
  have hDet₀ : (1 + A₀).det = Complex.exp c * crossoverFiniteDet₂ A₀ :=
    det_one_add_crossoverPhysicalGaugedBorderNormalized_at_zero x u g h R Z₀ hG
  have hDet₁ : (1 + A₁).det = Complex.exp c * crossoverFiniteDet₂ A₁ :=
    det_one_add_crossoverPhysicalGaugedBorderNormalized_at_zero x u g h R Z₁ hG
  have hFrob := ginibreComplexFrobeniusSq_crossoverPhysicalGaugedBorderNormalized_sub_le x u G Z₀ Z₁
  rw [hDet₀, hDet₁, ← mul_sub, norm_mul, Complex.norm_exp]
  have hExp : Real.exp c.re ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      simp only [c, Complex.neg_re, Complex.natCast_re]
      exact neg_nonpos.mpr (Nat.cast_nonneg _))
  refine (mul_le_of_le_one_left (norm_nonneg _) hExp).trans ((norm_crossoverFiniteDet₂_sub_le A₀ A₁).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFrob) (Real.exp_nonneg _)

theorem norm_exp_mul_det_crossoverPhysicalGaugedBorderNormalized_sub_le_at_zero (x : X) (u : J → U)
    (g h R : J → M) (Z₀ Z₁ : D) (η₀ η₁ : ℂ) {H M₀ E : ℝ}
    (hG : IsUnit (ginibreRingGaugedAugmented g h R u 0).det)
    (hη₀ : η₀.re ≤ M₀) (hη₁ : η₁.re ≤ M₀) (hE : E ≤ 1) (hη : ‖η₁ - η₀‖ ≤ E) :
    let G := ginibreRingGaugedAugmented g h R u 0
    let A₀ := crossoverPhysicalGaugedBorderNormalized x u G Z₀
    let A₁ := crossoverPhysicalGaugedBorderNormalized x u G Z₁
    ginibreComplexFrobeniusSq A₀ ≤ H → ginibreComplexFrobeniusSq A₁ ≤ H →
    ‖Complex.exp η₁ * (1 + A₁).det - Complex.exp η₀ * (1 + A₀).det‖ ≤
      Real.exp M₀ * (Real.exp (4 * H + 1) * Real.sqrt (‖G⁻¹‖ ^ 2 * (2 * ginibreComplexFrobeniusSq (Z₁ - Z₀))) +
        2 * Real.exp (H / 2) * E) := by
  intro G A₀ A₁ hA₀ hA₁
  let c := -(Fintype.card (P ⊕ P) : ℂ)
  have hDet₀ : (1 + A₀).det = Complex.exp c * crossoverFiniteDet₂ A₀ :=
    det_one_add_crossoverPhysicalGaugedBorderNormalized_at_zero x u g h R Z₀ hG
  have hDet₁ : (1 + A₁).det = Complex.exp c * crossoverFiniteDet₂ A₁ :=
    det_one_add_crossoverPhysicalGaugedBorderNormalized_at_zero x u g h R Z₁ hG
  have hSplit : Complex.exp η₁ * (1 + A₁).det - Complex.exp η₀ * (1 + A₀).det =
      Complex.exp c * (Complex.exp η₁ * crossoverFiniteDet₂ A₁ - Complex.exp η₀ * crossoverFiniteDet₂ A₀) := by
    rw [hDet₀, hDet₁]
    ring
  have hExp : Real.exp c.re ≤ 1 := Real.exp_le_one_iff.mpr (by
    simp only [c, Complex.neg_re, Complex.natCast_re]
    exact neg_nonpos.mpr (Nat.cast_nonneg _))
  have hSize : 2 * (ginibreComplexFrobeniusSq A₀ + ginibreComplexFrobeniusSq A₁) + 1 ≤ 4 * H + 1 := by
    linarith only [hA₀, hA₁]
  have hD := (norm_crossoverFiniteDet₂_sub_le A₀ A₁).trans
    (mul_le_mul (Real.exp_le_exp.mpr hSize) (Real.sqrt_le_sqrt
      (ginibreComplexFrobeniusSq_crossoverPhysicalGaugedBorderNormalized_sub_le x u G Z₀ Z₁))
      (Real.sqrt_nonneg _) (Real.exp_nonneg _))
  rw [hSplit, norm_mul, Complex.norm_exp]
  exact (mul_le_of_le_one_left (norm_nonneg _) hExp).trans
    (norm_crossoverArcWeightedDet₂_sub_le A₀ A₁ η₀ η₁ hA₀ hη₀ hη₁ hE hη hD)

end NHBandPoisson
