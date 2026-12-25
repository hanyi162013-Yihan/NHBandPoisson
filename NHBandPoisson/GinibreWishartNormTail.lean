module

public import NHBandPoisson.GinibreWeightedRadialTail

/-! A product of finitely many entries does not destroy the one-site Wishart norm tail. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem measure_ginibreWishart_matrix_far_le (W : ℕ) (hW : 0 < W)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ginibreScaledWishartLaw (W:ℝ) W k {R : M | 4*ε ≤ ‖R-(1:M)‖} ≤
      ENNReal.ofReal (4*(k:ℝ)^2 * Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ))) := by
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  let _ : IsProbabilityMeasure μ := by
    have hm : Measurable (fun R : M ↦ ((W:ℝ)⁻¹:ℝ) • R) := measurable_const_smul _
    exact (Measure.isProbabilityMeasure_map_iff
      (μ:=complexWishartLaw W k) hm.aemeasurable).mpr inferInstance
  let c := ginibreWishartTwoSidedRate ε
  let B := {R : M | 4*ε ≤ ‖R-(1:M)‖}
  change μ B ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  have h : μ.real B ≤ (2*(k:ℝ)^2)*(Real.exp (-((ε-Real.log (1+ε))*(W:ℝ))) +
        Real.exp (-((-ε-Real.log (1-ε))*(W:ℝ)))) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hW.ne'
    simpa only [μ,B,dist_eq_norm,Nat.cast_succ] using
      (measureReal_ginibreWishart_matrix_far (k:=k) r hε hε')
  have h₁ : c ≤ ε-Real.log (1+ε) := min_le_left _ _
  have h₂ : c ≤ -ε-Real.log (1-ε) := min_le_right _ _
  have hExp (x : ℝ) (hx : c ≤ x) : Real.exp (-(x*(W:ℝ))) ≤ Real.exp (-c*(W:ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hx (by positivity))
  calc
    _ ≤ _ := h
    _ ≤ (2*(k:ℝ)^2)*(Real.exp (-c*(W:ℝ))+Real.exp (-c*(W:ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hExp _ h₁) (hExp _ h₂)) (by positivity)
    _ = _ := by unfold c; ring

theorem lintegral_ginibreWishart_matrix_far_pow_le (W : ℕ) (hk : 0 < k) (hkw : k ≤ W)
    (p : ℕ) (hp : 4*p ≤ W) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    (∫⁻ R : M in {R : M | 4*ε ≤ ‖R-(1:M)‖}, ENNReal.ofReal ((1+‖R‖)^p)
      ∂ginibreScaledWishartLaw (W:ℝ) W k) ≤
      ENNReal.ofReal (Real.exp (4*(k:ℝ)*(p:ℝ)))^(1/2:ℝ) *
        ENNReal.ofReal (4*(k:ℝ)^2 * Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ)))^(1/2:ℝ) := by
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  let B := {R : M | 4*ε ≤ ‖R-(1:M)‖}
  let f (R : M) := ENNReal.ofReal ((1+‖R‖)^p)
  let g := B.indicator (fun _ : M ↦ (1:ℝ≥0∞))
  have hDist : Continuous (fun R : M ↦ ‖R-(1:M)‖) := (continuous_id.sub continuous_const).norm
  have hMark : Continuous (fun R : M ↦ (1+‖R‖)^p) := (continuous_const.add continuous_norm).pow p
  have hB : MeasurableSet B := measurableSet_le measurable_const hDist.measurable
  have hf : Measurable f := hMark.measurable.ennreal_ofReal
  have hg : Measurable g := measurable_const.indicator hB
  have hProd (R : M) : B.indicator f R=f R*g R := by
    by_cases hR : R ∈ B <;> simp [g,hR]
  have hGSq (R : M) : (g R)^2=g R := by
    by_cases hR : R ∈ B <;> simp [g,hR]
  have hFSq (R : M) : (f R)^2=ENNReal.ofReal ((1+‖R‖)^(2*p)) := by
    unfold f
    rw [← ENNReal.ofReal_pow (by positivity),← pow_mul,Nat.mul_comm p]
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h₂ hf.aemeasurable hg.aemeasurable
  have h' : (∫⁻ R, f R*g R ∂μ) ≤
      (∫⁻ R, (f R)^2 ∂μ)^(1/2:ℝ)*(∫⁻ R, (g R)^2 ∂μ)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,← one_div,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
      ENNReal.rpow_natCast] using h
  change (∫⁻ R in B, f R ∂μ) ≤ _
  rw [← lintegral_indicator hB]
  simp_rw [hProd]
  refine h'.trans ?_
  simp_rw [hFSq,hGSq]
  unfold g
  rw [lintegral_indicator_const hB,one_mul]
  apply mul_le_mul'
  · apply ENNReal.rpow_le_rpow _ (by norm_num)
    have hW := lintegral_ginibreScaledWishartLaw_one_add_norm_pow_le hk hkw (2*p) (by omega)
    have he : 2*(k:ℝ)*((2*p:ℕ):ℝ)=4*(k:ℝ)*(p:ℝ) := by push_cast; ring
    rwa [he] at hW
  · exact ENNReal.rpow_le_rpow (measure_ginibreWishart_matrix_far_le W (hk.trans_le hkw) hε hε')
      (by norm_num)

end NHBandPoisson
