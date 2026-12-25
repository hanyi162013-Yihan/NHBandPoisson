module

public import NHBandPoisson.CrossoverPhysicalCausalKernelError
public import NHBandPoisson.CrossoverPhysicalGaugedBorder
public import NHBandPoisson.CrossoverPhysicalIdealBounds
public import NHBandPoisson.CrossoverPhysicalResponseReindex
public import NHBandPoisson.GinibreCycleNormalStability

/-! The Hilbert--Schmidt cutoff for the actual physical border follows
from bounds on the lifted residual, the inverse chart, and the height frame. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "I" => J × P
local notation "A" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "D" => Matrix I I ℂ
local notation "X" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

private theorem crossoverRectangularFrobeniusSq_eq_trace_adjoint_mul
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] (C : Matrix I₁ I₂ ℂ) :
    crossoverRectangularFrobeniusSq C = (Cᴴ * C).trace.re := by
  unfold crossoverRectangularFrobeniusSq Matrix.trace
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem crossoverRectangularFrobeniusSq_fromBlocks_diagonal
    {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [Fintype I₂] [Fintype J₁] [Fintype J₂]
    (D₁ : Matrix I₁ J₁ ℂ) (D₂ : Matrix I₂ J₂ ℂ) :
    crossoverRectangularFrobeniusSq (Matrix.fromBlocks D₁ 0 0 D₂) =
      crossoverRectangularFrobeniusSq D₁ + crossoverRectangularFrobeniusSq D₂ := by
  simp only [crossoverRectangularFrobeniusSq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero, zero_add]

theorem crossoverRectangularFrobeniusSq_crossoverPhysicalRawNormals_le (x : X) :
    let S := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)
    crossoverRectangularFrobeniusSq (crossoverPhysicalRawNormals x) ≤
      (‖S‖ ^ 2 + ‖S⁻¹‖ ^ 2) * (Fintype.card P : ℝ) := by
  intro S
  let v : Matrix ((P × Fin l) ⊕ P) P ℂ := ginibreCycleNormalColumns l
  let e := Equiv.sumCongr (ginibreCycleModeToRingIndex l P) (ginibreCycleModeToRingIndex l P)
  change crossoverRectangularFrobeniusSq ((Matrix.fromBlocks (S * v) 0 0 (S⁻¹ᴴ * v)).submatrix
    e.symm (Equiv.refl (P ⊕ P))) ≤ _
  rw [crossoverRectangularFrobeniusSq_submatrix_equiv, crossoverRectangularFrobeniusSq_fromBlocks_diagonal]
  have hv : crossoverRectangularFrobeniusSq v = (Fintype.card P : ℝ) := by
    rw [crossoverRectangularFrobeniusSq_eq_trace_adjoint_mul, ginibreCycleNormalColumns_gram, Matrix.trace_one]
    simp
  calc
    _ ≤ ‖S‖ ^ 2 * crossoverRectangularFrobeniusSq v + ‖S⁻¹ᴴ‖ ^ 2 * crossoverRectangularFrobeniusSq v :=
      add_le_add (crossoverRectangularFrobeniusSq_mul_left_le _ _) (crossoverRectangularFrobeniusSq_mul_left_le _ _)
    _ = _ := by rw [hv, Matrix.l2_opNorm_conjTranspose, add_mul]

theorem ginibreComplexFrobeniusSq_crossoverPhysicalGaugedBorderNormalized_le
    (x : X) (u : J → ComplexUnitary F) (G : A) (Z : D) :
    let S := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)
    ginibreComplexFrobeniusSq (crossoverPhysicalGaugedBorderNormalized x u G Z) ≤
      (Fintype.card (P ⊕ P) : ℝ) + (1 + ‖G⁻¹‖ ^ 2) * (‖S‖ ^ 2 + ‖S⁻¹‖ ^ 2) * (Fintype.card P : ℝ) +
        2 * ‖G⁻¹‖ ^ 2 * ginibreComplexFrobeniusSq Z := by
  intro S
  let C := crossoverPhysicalRawNormals x
  let U := ginibreRingSiteFlavorUnitary u
  let L₀ := ginibreAugmentedLeftUnitary U
  let R₀ := ginibreAugmentedRightUnitary U
  let E := crossoverPhysicalGaugedResidual u Z
  have hR₀ : crossoverRectangularFrobeniusSq (Cᴴ * R₀.val) ≤ crossoverRectangularFrobeniusSq C := by
    have h := crossoverRectangularFrobeniusSq_mul_right_le Cᴴ R₀.val
    rwa [CStarRing.norm_coe_unitary R₀, one_pow, one_mul, crossoverRectangularFrobeniusSq_adjoint] at h
  have hL₀ : crossoverRectangularFrobeniusSq (L₀.val * C) ≤ crossoverRectangularFrobeniusSq C := by
    have h := crossoverRectangularFrobeniusSq_mul_left_le L₀.val C
    rwa [CStarRing.norm_coe_unitary L₀, one_pow, one_mul] at h
  have hE : ginibreComplexFrobeniusSq E = 2 * ginibreComplexFrobeniusSq Z := by
    simpa [E, crossoverPhysicalGaugedResidual, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul]
      using ginibreComplexFrobeniusSq_crossoverPhysicalGaugedResidual_sub u Z 0
  have hId : ginibreComplexFrobeniusSq (-(1 : Matrix (P ⊕ P) (P ⊕ P) ℂ)) = (Fintype.card (P ⊕ P) : ℝ) := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
      neg_mul_neg, Matrix.one_mul, Matrix.trace_one, Complex.natCast_re]
  change ginibreComplexFrobeniusSq (Matrix.fromBlocks (-(1 : Matrix (P ⊕ P) (P ⊕ P) ℂ))
    (Cᴴ * R₀.val) (G⁻¹ * (L₀.val * C)) (G⁻¹ * E)) ≤ _
  rw [ginibreComplexFrobeniusSq_fromBlocks, hId]
  have h := add_le_add
    (add_le_add (add_le_add_right hR₀ (Fintype.card (P ⊕ P) : ℝ))
      ((crossoverRectangularFrobeniusSq_mul_left_le G⁻¹ (L₀.val * C)).trans (mul_le_mul_of_nonneg_left hL₀ (sq_nonneg _))))
    (ginibreComplexFrobeniusSq_mul_le G⁻¹ E)
  refine h.trans ?_
  rw [hE]
  have hC := crossoverRectangularFrobeniusSq_crossoverPhysicalRawNormals_le x
  calc
    _ = (Fintype.card (P ⊕ P) : ℝ) + (1 + ‖G⁻¹‖ ^ 2) * crossoverRectangularFrobeniusSq C +
        2 * ‖G⁻¹‖ ^ 2 * ginibreComplexFrobeniusSq Z := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 1 + ‖G⁻¹‖ ^ 2)]

end NHBandPoisson
