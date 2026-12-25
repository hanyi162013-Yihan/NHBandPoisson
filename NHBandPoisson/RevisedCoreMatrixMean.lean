module

public import NHBandPoisson.RevisedCoreSignMean

/-! The first half of the two-end completion estimate. In the simultaneous
eigenbasis of the two boundary Gram matrices, sign symmetry of the inverse
rows turns lower bounds on their expected ℓ¹ norms into a lower bound on
the sum of observed column norms. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def revisedCoreImage (P : Matrix I J ℂ) (i : J) (Y : Matrix J J ℂ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 ((P * Y).col i)

omit [Fintype I] [DecidableEq J] in
theorem continuous_revisedCoreImage (P : Matrix I J ℂ) (i : J) :
    Continuous (revisedCoreImage P i) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ ℂ)
  exact e.symm.continuous.comp (continuous_pi fun k ↦
    (continuous_const.matrix_mul continuous_id).matrix_elem k i)

omit [Fintype I] in
theorem revisedCoreImage_sign (P : Matrix I J ℂ) (i : J) (Y : Matrix J J ℂ)
    (σ : J → Bool) :
    revisedCoreImage P i (Matrix.diagonal (revisedCoreSign σ) * Y) =
      ∑ j, revisedCoreSign σ j •
        (Y j i • (WithLp.toLp 2 (P.col j) : EuclideanSpace ℂ I)) := by
  ext k
  simp only [revisedCoreImage,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
    Matrix.mul_apply,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

def RevisedCoreRowSigns (μ : Measure (Matrix J J ℂ)) : Prop :=
  ∀ σ : J → Bool,
    MeasurePreserving (fun Y ↦ Matrix.diagonal (revisedCoreSign σ) * Y) μ μ

theorem revisedCoreImage_sign_mean (μ : Measure (Matrix J J ℂ)) (h : RevisedCoreRowSigns μ)
    (P : Matrix I J ℂ) (i : J) :
    (∑ j, ENNReal.ofReal (∑ k, ‖P k j‖^2) * ∫⁻ Y, ENNReal.ofReal ‖Y j i‖ ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (matrixSquareMass P)) *
        (ENNReal.ofReal 8 * ∫⁻ Y, ENNReal.ofReal ‖revisedCoreImage P i Y‖ ∂μ) := by
  let u (j : J) : EuclideanSpace ℂ I := WithLp.toLp 2 (P.col j)
  let X (j : J) (Y : Matrix J J ℂ) := Y j i • u j
  have hm (j : J) : Measurable (X j) :=
    (measurable_id.eval_matrix (i:=j) (j:=i)).smul measurable_const
  have hσ (σ : J → Bool) :
      (∫⁻ Y, ENNReal.ofReal ‖∑ j, revisedCoreSign σ j • X j Y‖ ∂μ) ≤
        ∫⁻ Y, ENNReal.ofReal ‖revisedCoreImage P i Y‖ ∂μ := by
    have he := (h σ).lintegral_comp (continuous_revisedCoreImage P i).measurable.norm.ennreal_ofReal
    simp only [revisedCoreImage_sign] at he
    exact he.le
  have hs (j : J) : ‖u j‖^2 = ∑ k, ‖P k j‖^2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hb := revisedCore_weighted_sign_expectation μ X hm (fun j ↦ ‖u j‖)
    (fun _ ↦ norm_nonneg _) hσ
  have hpt (j : J) : ENNReal.ofReal ‖u j‖ * (∫⁻ Y, ENNReal.ofReal ‖X j Y‖ ∂μ) =
      ENNReal.ofReal (∑ k, ‖P k j‖^2) * ∫⁻ Y, ENNReal.ofReal ‖Y j i‖ ∂μ := by
    simp only [X,norm_smul,ENNReal.ofReal_mul (norm_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm _ (ENNReal.ofReal ‖u j‖),
      ← mul_assoc,← ENNReal.ofReal_mul (norm_nonneg _),← sq,hs]
  simp_rw [hpt,hs] at hb
  exact hb

set_option maxHeartbeats 650000 in
theorem revisedCoreImage_sum_lower (μ : Measure (Matrix J J ℂ)) (h : RevisedCoreRowSigns μ)
    (P : Matrix I J ℂ) {c : ℝ}
    (hRow : ∀ j, ENNReal.ofReal c ≤ ∑ i, ∫⁻ Y, ENNReal.ofReal ‖Y j i‖ ∂μ) :
    ENNReal.ofReal (Real.sqrt (matrixSquareMass P)) * ENNReal.ofReal c ≤
      ENNReal.ofReal 8 * ∑ i, ∫⁻ Y, ENNReal.ofReal ‖revisedCoreImage P i Y‖ ∂μ := by
  have hM := matrixSquareMass_nonneg P
  rcases hM.eq_or_lt with h0|hpos
  · simp [← h0]
  let N := ENNReal.ofReal (Real.sqrt (matrixSquareMass P))
  have hN : N ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos_of_pos hpos)).ne'
  apply (ENNReal.mul_le_mul_iff_right hN (show N ≠ ∞ from ENNReal.ofReal_ne_top)).mp
  have he : N*N = ∑ j, ENNReal.ofReal (∑ k, ‖P k j‖^2) := by
    unfold N
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← sq,Real.sq_sqrt hM,matrixSquareMass,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  change N * (N * ENNReal.ofReal c) ≤ _
  rw [← mul_assoc,he,Finset.sum_mul]
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ mul_le_mul_of_nonneg_left (hRow j)
    (show 0 ≤ ENNReal.ofReal (∑ k, ‖P k j‖^2) from zero_le))
  refine h₁.trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun i _ ↦ revisedCoreImage_sign_mean μ h P i)

end NHBandPoisson
