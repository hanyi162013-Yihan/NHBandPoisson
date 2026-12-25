module

public import NHBandPoisson.ExponentialExtremeCoordinateProcess
public import NHBandPoisson.RescaledReciprocalQuantile
public import NHBandPoisson.UnitExponentialUniformLevel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Under rescaling, the expected Laplace deficit of one reciprocal
energy converges against the exponential intensity. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal CompactlySupported Topology

namespace NHBandPoisson

set_option maxHeartbeats 4200000 in
private theorem mul_integral_reciprocal_eq_integral_rescaledQuantile {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (β C : ℝ) {W : ℕ} (hW : 0 < W) {H : ℝ → ℝ} (hH : Measurable H)
    (hNeg : ∀ y < -Real.log W, H (rescaledReciprocalQuantile μ β C W y) = 0) :
    (W:ℝ)*(∫ x, H (β/x-Real.log (C*(W:ℝ))) ∂μ) =
      ∫ y : ℝ, H (rescaledReciprocalQuantile μ β C W y)*Real.exp (-y) := by
  let g := rescaledReciprocalQuantile μ β C W
  let T (x : ℝ) := realProbabilityQuantile μ (Real.exp (-x))
  let K (x : ℝ) := H (β/x-Real.log (C*(W:ℝ)))
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hT : Measurable T := (measurable_realProbabilityQuantile μ).comp
    (Real.continuous_exp.comp continuous_neg).measurable
  have hK : Measurable K := hH.comp
    ((measurable_const.div measurable_id).sub measurable_const)
  have he : (∫ x, K x ∂μ) = ∫ x, H (g (x-Real.log W)) ∂expMeasure 1 := by
    calc
      _ = ∫ x, K x ∂((expMeasure 1).map T) :=
        congrArg (fun ν : Measure ℝ ↦ ∫ x, K x ∂ν) (map_unitExp_probabilityQuantile μ).symm
      _ = ∫ x, K (T x) ∂expMeasure 1 := integral_map hT.aemeasurable hK.aestronglyMeasurable
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x ↦ by
          unfold K T g rescaledReciprocalQuantile
          simp only [sub_add_cancel]
  change (W:ℝ)*(∫ x, K x ∂μ) = _
  rw [he]
  have hPDF : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have hTop : ∀ᵐ x : ℝ ∂volume, exponentialPDF 1 x < ⊤ := ae_of_all _ fun x ↦ by
    rw [exponentialPDF_eq]
    exact ENNReal.ofReal_lt_top
  change (W:ℝ)*(∫ x, H (g (x-Real.log W)) ∂(volume : Measure ℝ).withDensity (exponentialPDF 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hPDF hTop]
  have hDrop : (fun x : ℝ ↦ (exponentialPDF 1 x).toReal • H (g (x-Real.log W))) =
      fun x ↦ H (g (x-Real.log W))*Real.exp (-x) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx,one_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
        smul_eq_mul,one_mul,mul_comm]
    · have hNeg' := hNeg (x-Real.log W) (by linarith)
      change (exponentialPDF 1 x).toReal • H (g (x-Real.log W)) = _
      rw [show H (g (x-Real.log W)) = 0 from hNeg',smul_zero,zero_mul]
  rw [hDrop]
  let F (y : ℝ) := H (g y)*Real.exp (-y)
  have hSub : (fun x : ℝ ↦ H (g (x-Real.log W))*Real.exp (-x)) =
      fun x ↦ F (x + -Real.log W)/(W:ℝ) := by
    funext x
    unfold F
    rw [← sub_eq_add_neg,show -(x-Real.log W) = -x+Real.log W by ring,
      Real.exp_add,Real.exp_log hW']
    field_simp [hW'.ne']
  rw [hSub,integral_div,integral_add_right_eq_self]
  change (W:ℝ)*((∫ y : ℝ, F y)/(W:ℝ)) = ∫ y : ℝ, F y
  field_simp [hW'.ne']

set_option maxHeartbeats 4900000 in
theorem tendsto_mul_integral_reciprocal_laplaceDeficit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 < C) (hZero : cdf μ 0 = 0)
    (hInv : Tendsto (fun u : ℝ ↦ β/realProbabilityQuantile μ u+Real.log u)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.log C))) (f : CompactLaplaceTest ℝ) :
    Tendsto (fun W : ℕ ↦ (W:ℝ)*(∫ x, 1-Real.exp (-f.val (β/x-Real.log (C*(W:ℝ)))) ∂μ))
      atTop (𝓝 (∫ y : ℝ, (1-Real.exp (-f.val y))*Real.exp (-y))) := by
  obtain ⟨a,b,hBounds⟩ := exists_bounds_on_realCompactTest f.val
  let J := Icc (a-1) (b+1)
  let g := rescaledReciprocalQuantile μ β C
  let H (y : ℝ) := 1-Real.exp (-f.val y)
  let F (W : ℕ) (y : ℝ) := H (g W y)*Real.exp (-y)
  have hH : Continuous H := continuous_const.sub f.val.continuous.neg.rexp
  have hHB (y : ℝ) : H y ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property _))),
      sub_le_self _ (Real.exp_pos _).le⟩
  have hI : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) J :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_compact isCompact_Icc
  have hM : ∀ᶠ W : ℕ in atTop, AEStronglyMeasurable (F W) (volume.restrict J) :=
    Eventually.of_forall fun W ↦ ((hH.measurable.comp (measurable_rescaledReciprocalQuantile μ β C W)).mul
      (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
  have hB : ∀ᶠ W : ℕ in atTop, ∀ᵐ y ∂volume.restrict J, ‖F W y‖ ≤ Real.exp (-y) :=
    Eventually.of_forall fun W ↦ ae_of_all _ fun y ↦ by
      change ‖H (g W y)*Real.exp (-y)‖ ≤ Real.exp (-y)
      rw [Real.norm_of_nonneg (mul_nonneg (hHB _).1 (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hHB _).2
  have hPoint : ∀ᵐ y ∂volume.restrict J, Tendsto (fun W ↦ F W y) atTop (𝓝 (H y*Real.exp (-y))) :=
    ae_of_all _ fun y ↦ (hH.continuousAt.tendsto.comp (tendsto_rescaledReciprocalQuantile hC hInv y)).mul_const _
  have h := tendsto_integral_filter_of_dominated_convergence _ hM hB hI hPoint
  have hRef : (∫ y in J, H y*Real.exp (-y)) = ∫ y : ℝ, H y*Real.exp (-y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have he : f.val y = 0 := by
      by_contra hF
      obtain ⟨hL,hU⟩ := hBounds y hF
      exact hy ⟨by linarith,by linarith⟩
    simp [H,he]
  rw [hRef] at h
  refine h.congr' ?_
  filter_upwards [eventually_rescaledReciprocalQuantile_preimage_subset_Icc hβ hC hZero hInv a b,
    eventually_gt_atTop (0:ℕ)] with W hLoc hW
  have hOut (y : ℝ) (hy : y ∉ J) : H (g W y) = 0 := by
    have he : f.val (g W y) = 0 := by
      by_contra hF
      exact hy (hLoc.2 (hBounds (g W y) hF))
    simp [H,he]
  have hNeg (y : ℝ) (hy : y < -Real.log W) : H (g W y) = 0 :=
    hOut y fun hj ↦ (hy.trans hLoc.1).not_ge hj.1
  change (∫ y in J, F W y) = (W:ℝ)*(∫ x, H (β/x-Real.log (C*(W:ℝ))) ∂μ)
  rw [mul_integral_reciprocal_eq_integral_rescaledQuantile β C hW hH.measurable hNeg]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [F,hOut y hy]

end NHBandPoisson
