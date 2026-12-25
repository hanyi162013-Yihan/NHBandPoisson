module

public import NHBandPoisson.CenteredRingGaussianInnovation
public import NHBandPoisson.CyclicGaussianMeanDerivative
public import NHBandPoisson.GaussianMatrixMomentDual

/-! The Gaussian innovation can be chosen to commute with cyclic
rotations and to annihilate the constant direction. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

def scaledCenteredRingIncrementCLM (k : ℕ) (W : ℝ) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] RingIncrements (k + 1) :=
  (Real.sqrt W)⁻¹ • (ContinuousLinearMap.fst ℝ (RingIncrements (k + 1)) ℝ).comp
    (addRingMeanEquiv k).symm.toContinuousLinearMap

theorem scaledCenteredRingIncrementCLM_apply (k : ℕ) (W : ℝ) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    scaledCenteredRingIncrementCLM k W x = scaledCenteredRingIncrement k W x := rfl

set_option maxHeartbeats 3000000 in
theorem exists_cyclic_quadraticRingGaussianIncrementLaw_innovation {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) {q : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1 - δ) (k : ℕ) :
    let ℓ := k + 1
    let E := EuclideanSpace ℝ (Fin ℓ)
    ∃ B : E →L[ℝ] E,
      ‖B‖ ≤ 12 / δ ∧
      (∀ x, B (cyclicGaussianRotate ℓ x) = cyclicGaussianRotate ℓ (B x)) ∧
      B (WithLp.toLp 2 (fun _ ↦ 1)) = 0 ∧
      (∀ x, ∑ i, B x i = 0) ∧
      ∀ {W : ℝ}, 0 < W →
        (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements ℓ)) =
          (stdGaussian E).map ((scaledCenteredRingIncrementCLM k W).comp B) := by
  intro ℓ E
  obtain ⟨κ, ρ, hκ, hρ, hD, hB⟩ := exists_flatScore_cyclicFactor_parameters hq hδ hδ' hBulk
  let R := cyclicGaussianRotate ℓ
  let M := cyclicInnovationMatrix ρ ℓ
  let U := rectangularEuclideanLinear M
  let T := rectangularEuclideanLinear M⁻¹
  let C := rectangularEuclideanLinear (ringCenterMatrix ℓ)
  let a := (Real.sqrt κ)⁻¹
  let B : E →L[ℝ] E := a • C.comp T
  have hρ' : |ρ| < 1 := by linarith only [hρ, hδ]
  have hκp : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 9).trans_le hκ
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hκp)
  have hDet := (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_cyclicInnovationMatrix hρ' ℓ)
  have hU (x : E) : U x = x - ρ • R x := by
    ext i
    change (M *ᵥ x.ofLp) i = x i - ρ * x ((finRotate ℓ).symm i)
    exact cyclicInnovationMatrix_mulVec ρ x.ofLp i
  have hUT (x : E) : U (T x) = x := by
    ext i
    change (M *ᵥ (M⁻¹ *ᵥ x.ofLp)) i = x i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hDet, Matrix.one_mulVec]
  have hTU (x : E) : T (U x) = x := by
    ext i
    change (M⁻¹ *ᵥ (M *ᵥ x.ofLp)) i = x i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hDet, Matrix.one_mulVec]
  have hTR (x : E) : T (R x) = R (T x) := by
    have hUR := hU (R (T x))
    rw [← map_smul, ← map_sub, ← hU, hUT] at hUR
    rw [← hUR, hTU]
  have hTNorm : ‖T‖ ≤ (1 - |ρ|)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr hρ').le)
    intro x
    have h₁ : ‖T x‖ ≤ ‖x‖ + |ρ| * ‖T x‖ := by
      have h' := norm_add_le (U (T x)) (ρ • R (T x))
      rw [show U (T x) + ρ • R (T x) = T x by rw [hU, sub_add_cancel], hUT,
        norm_smul, R.norm_map, Real.norm_eq_abs] at h'
      exact h'
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (sub_pos.mpr hρ')).mpr (by nlinarith only [h₁])
  have hC (x : E) (i : Fin ℓ) : C x i = x i - (∑ j, x j) / (ℓ : ℝ) := by
    change (ringCenterMatrix ℓ *ᵥ x.ofLp) i = _
    rw [ringCenterMatrix_mulVec]
    rfl
  have hCR (x : E) : C (R x) = R (C x) := by
    ext i
    rw [hC, show R (C x) i = C x ((finRotate ℓ).symm i) from cyclicGaussianRotate_apply _ i, hC]
    simp only [R, cyclicGaussianRotate_apply, Equiv.sum_comp (finRotate ℓ).symm (fun j ↦ x j)]
  have hCNorm : ‖C‖ ≤ 2 := by
    apply norm_rectangularEuclideanLinear_le_of_sum_abs _ (by norm_num)
    · intro i
      exact sum_abs_matrix_col_le_of_sum_abs_mulVec_le (ringCenterMatrix ℓ)ᵀ
        (by rw [transpose_ringCenterMatrix]; exact sum_abs_ringCenterMatrix_mulVec_le (Nat.succ_pos k)) i
    · exact sum_abs_matrix_col_le_of_sum_abs_mulVec_le (ringCenterMatrix ℓ)
        (sum_abs_ringCenterMatrix_mulVec_le (Nat.succ_pos k))
  have ha₃ : a ≤ 3 := by
    have hs : (1 : ℝ) / 3 ≤ Real.sqrt κ := by
      rw [← Real.sqrt_sq (by norm_num : 0 ≤ (1 : ℝ) / 3)]
      exact Real.sqrt_le_sqrt (by norm_num at hκ ⊢; exact hκ)
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) hs
    simpa only [a, inv_div, div_one] using h
  have hden : (1 - |ρ|)⁻¹ ≤ 2 / δ := by
    simpa only [inv_div] using (inv_anti₀ (by positivity : 0 < δ / 2)
      (show δ / 2 ≤ 1 - |ρ| by linarith only [hρ]))
  have hNorm : ‖B‖ ≤ 12 / δ := by
    unfold B
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left (C.opNorm_comp_le T) ha.le).trans ?_
    have hT₂ := hTNorm.trans hden
    exact (mul_le_mul ha₃ (mul_le_mul hCNorm hT₂ (norm_nonneg _) (by norm_num))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).trans_eq (by ring)
  have hBR (x : E) : B (R x) = R (B x) := by
    simp only [B, smul_apply, ContinuousLinearMap.comp_apply, hTR, hCR, map_smul]
  have hConst : B (WithLp.toLp 2 (fun _ ↦ 1)) = 0 := by
    let u : E := WithLp.toLp 2 (fun _ ↦ (1 - ρ)⁻¹)
    have hUu : U u = WithLp.toLp 2 (fun _ ↦ 1) := by
      rw [hU]
      ext i
      change (1 - ρ)⁻¹ - ρ * (1 - ρ)⁻¹ = 1
      have hρne : 1 - ρ ≠ 0 := (sub_pos.mpr ((le_abs_self ρ).trans_lt hρ')).ne'
      field_simp [hρne]
    have hCu : C u = 0 := by
      ext i
      rw [hC]
      change (1 - ρ)⁻¹ - (∑ _ : Fin ℓ, (1 - ρ)⁻¹) / (ℓ : ℝ) = 0
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hℓ : (ℓ : ℝ) ≠ 0 := by unfold ℓ; positivity
      field_simp [hℓ]
      simp
    simp only [← hUu, B, smul_apply, ContinuousLinearMap.comp_apply, hTU, hCu, smul_zero]
  have hSum (x : E) : ∑ i, B x i = 0 := by
    change ∑ i, a * (C (T x) i) = 0
    rw [← Finset.mul_sum]
    have h : ∑ i, C (T x) i = 0 := by
      change ∑ i, (ringCenterMatrix ℓ *ᵥ (T x).ofLp) i = 0
      rw [ringCenterMatrix_mulVec]
      exact sum_quadraticRingCenteredIncrement _
    rw [h, mul_zero]
  refine ⟨B, hNorm, hBR, hConst, hSum, ?_⟩
  intro W hW
  let μ := stdGaussian E
  let A := rectangularEuclideanLinear (cyclicGaussianInnovationMatrix κ ρ W ℓ)
  let s := (Real.sqrt W)⁻¹
  let P (x : E) := ((addRingMeanEquiv k).symm x).1
  have hGauss : μ.map A = quadraticRingReferenceGaussian q W ℓ := by
    rw [map_stdGaussian_rectangularEuclideanLinear,
      cyclicGaussianInnovationMatrix_covariance hκp hW hρ' hD hB]
    rfl
  have hA (x : E) (i : Fin ℓ) : A x i = (s * a) * T x i := by
    change ((cyclicGaussianInnovationMatrix κ ρ W ℓ) *ᵥ x.ofLp) i = _
    rw [cyclicGaussianInnovationMatrix, Matrix.smul_mulVec, Real.sqrt_mul hW.le, mul_inv]
    rfl
  have hPM : Measurable P := (continuous_fst.comp (addRingMeanEquiv k).symm.continuous).measurable
  change (quadraticRingReferenceGaussian q W ℓ).map P = μ.map _
  rw [← hGauss, Measure.map_map hPM A.continuous.measurable]
  congr 1
  funext x
  apply Subtype.ext
  funext i
  rw [ContinuousLinearMap.comp_apply, scaledCenteredRingIncrementCLM_apply]
  change (P (A x)).val i = s * (P (B x)).val i
  simp only [P, addRingMeanEquiv_symm_fst, quadraticRingCenteredIncrement]
  rw [hSum, zero_div, sub_zero]
  simp_rw [hA, ← Finset.mul_sum]
  change (s * a) * T x i - (s * a) * (∑ j, T x j) / (ℓ : ℝ) = s * (a * C (T x) i)
  rw [hC]
  ring

end NHBandPoisson
