module

public import NHBandPoisson.CrossoverSourcePositiveCrossExpansion

/-! A trace-zero source removes the scalar part of the positive
quadratic contraction at a nonzero bulk center. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ} {J : Type*} [Fintype J]
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverRingFrameCrossQuadratic_eq_conjugated
    (e : Equiv.Perm J) (F H : J → M) (hF : ∀ i, F i = H i * (H i)ᴴ)
    (hH : ∀ i, IsUnit (H i).det) :
    let d := crossoverRingFrameDifference e F
    let t := crossoverRingFrameDifferenceSum e F
    crossoverRingFrameCrossQuadratic e F =
      ∑ i, H i * ((H i)⁻¹ * d i * (H i)⁻¹ᴴ) *
        ((H i)⁻¹ * t i * (H i)⁻¹ᴴ) * (H i)⁻¹ := by
  intro d t
  unfold crossoverRingFrameCrossQuadratic
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change d i * (F i)⁻¹ * t i * (F i)⁻¹ = _
  have hA : (F i)⁻¹ = (H i)⁻¹ᴴ * (H i)⁻¹ := by
    rw [hF, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
  calc
    _ = (H i * (H i)⁻¹) * d i * (F i)⁻¹ * t i * (F i)⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ (hH i), Matrix.one_mul]
    _ = _ := by rw [hA]; noncomm_ring

private theorem norm_trace_le_rank_mul_crossover_opNorm (A : M) : ‖A.trace‖ ≤ (k : ℝ) * ‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i : Fin k, ‖A i i‖) ≤ ∑ _i : Fin k, ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      let v : EuclideanSpace ℂ (Fin k) := PiLp.single 2 i 1
      have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
      have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin k) ℂ).symm (A *ᵥ ⇑v)) i).trans
        (A.l2_opNorm_mulVec v)
      rw [hv, mul_one] at h
      simpa [v, PiLp.ofLp_single, Matrix.mulVec_single_one] using h
    _ = _ := by simp [nsmul_eq_mul]

theorem norm_ginibreSchurFramePairing_traceZero_le
    (e : Equiv.Perm J) (F : J → M) (T : M) (hT : T.trace = 0) (c : ℂ)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hF : ∀ i, IsUnit (F i).det) (hFi : ∀ i, ‖(F i)⁻¹‖ ≤ B)
    (hStep : ∀ i, ‖crossoverRingFrameDifference e F i‖ ≤ η)
    (hS : ∀ i, IsUnit (frameMassThreePointAverage e F i).det)
    (hSi : ∀ i, ‖(frameMassThreePointAverage e F i)⁻¹‖ ≤ B) :
    ‖ginibreSchurFramePairing F (frameMassThreePointAverage e F) T 1‖ ≤
      (k : ℝ) * ‖T‖ * (B^3 * η * ∑ i, ‖crossoverRingFrameDifference e F i‖^2) +
      (k : ℝ) * ‖T‖ * (‖crossoverRingFrameCrossQuadratic e F - c • (1 : M)‖ / 9) := by
  let S := frameMassThreePointAverage e F
  let Z := (∑ i, F i * (S i)⁻¹) - (Fintype.card J : ℂ) • (1 : M)
  let Q := crossoverRingFrameCrossQuadratic e F
  let R := Z + (1 / 9 : ℂ) • Q
  have hBoundR : ‖R‖ ≤ B^3 * η * ∑ i, ‖crossoverRingFrameDifference e F i‖^2 :=
    norm_crossoverRingFrameCross_sub_quadratic_le e F hB hη hF hFi hStep hS hSi
  have hScalar (a : ℂ) : (Tᴴ * (a • (1 : M))).trace = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_conjTranspose, hT, star_zero,
      smul_zero]
  have hZ : ginibreSchurFramePairing F S T 1 = (Tᴴ * Z).trace := by
    unfold ginibreSchurFramePairing Z
    simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.trace_sub, hScalar, sub_zero,
      Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_assoc]
  have hQ : (Tᴴ * Q).trace = (Tᴴ * (Q - c • (1 : M))).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hScalar, sub_zero]
  have hSplit : (Tᴴ * Z).trace = (Tᴴ * R).trace -
      (1 / 9 : ℂ) * (Tᴴ * (Q - c • (1 : M))).trace := by
    unfold R
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hQ]
    ring
  have hTraceNorm (A : M) : ‖(Tᴴ * A).trace‖ ≤ (k : ℝ) * ‖T‖ * ‖A‖ := by
    refine (norm_trace_le_rank_mul_crossover_opNorm _).trans ?_
    rw [mul_assoc, ← Matrix.l2_opNorm_conjTranspose T]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
  change ‖ginibreSchurFramePairing F S T 1‖ ≤
    (k : ℝ) * ‖T‖ * (B^3 * η * ∑ i, ‖crossoverRingFrameDifference e F i‖^2) +
      (k : ℝ) * ‖T‖ * (‖Q - c • (1 : M)‖ / 9)
  rw [hZ, hSplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, show ‖(1 / 9 : ℂ)‖ = (1 / 9 : ℝ) by norm_num]
  refine (add_le_add ((hTraceNorm R).trans (mul_le_mul_of_nonneg_left hBoundR (by positivity)))
    (mul_le_mul_of_nonneg_left (hTraceNorm _) (by norm_num))).trans_eq ?_
  ring

end NHBandPoisson
