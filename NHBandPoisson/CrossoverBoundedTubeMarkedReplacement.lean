module

public import NHBandPoisson.CrossoverCenterPhysicalTubeDeterminant
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! On a bounded regular tube the determinant replacement is valid
inside any uniformly bounded complex marked integral. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 4300000 in
theorem tendsto_setIntegral_crossoverBoundedTube_marked_sub_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (E : ∀ n,Set (Ω n)) (hE : ∀ n,MeasurableSet (E n))
    (A D₁ D₂ : ∀ n,Ω n→ℂ) {C : ℝ} (hC : 0≤C)
    (hBound : ∀ᶠ n in atTop,∀ ω∈E n,‖A n ω‖≤C)
    (hInt : ∀ᶠ n in atTop,IntegrableOn (fun ω ↦ A n ω*D₁ n ω) (E n) (μ n) ∧
      IntegrableOn (fun ω ↦ A n ω*D₂ n ω) (E n) (μ n))
    (hError : Tendsto (fun n ↦ ∫⁻ ω in E n,ENNReal.ofReal ‖D₁ n ω-D₂ n ω‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ ω in E n,A n ω*D₁ n ω ∂μ n)-(∫ ω in E n,A n ω*D₂ n ω ∂μ n))
      atTop (𝓝 0) := by
  let F n := ENNReal.ofReal C*(∫⁻ ω in E n,ENNReal.ofReal ‖D₁ n ω-D₂ n ω‖ ∂μ n)
  have hF : Tendsto F atTop (𝓝 0) := by
    have h := (ENNReal.continuous_const_mul (a:=ENNReal.ofReal C) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hError
    change Tendsto F atTop (𝓝 (ENNReal.ofReal C*0)) at h
    rwa [mul_zero] at h
  have hR : Tendsto (fun n ↦ (F n).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hR
  filter_upwards [hBound,hInt,hF.eventually_lt_const (show (0:ℝ≥0∞)<1 by norm_num)] with n hn hi hFn
  rw [← integral_sub hi.1 hi.2]
  simp only [← mul_sub]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono (ne_of_lt (hFn.trans_le le_top)) ?_)
  calc
    _ ≤ ∫⁻ ω in E n,ENNReal.ofReal C*ENNReal.ofReal ‖D₁ n ω-D₂ n ω‖ ∂μ n := by
      refine setLIntegral_mono' (hE n) fun ω hω ↦ ?_
      rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hn ω hω)) le_rfl
    _ = F n := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end NHBandPoisson
