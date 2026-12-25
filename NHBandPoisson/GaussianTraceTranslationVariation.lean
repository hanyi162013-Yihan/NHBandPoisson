module

public import NHBandPoisson.ExponentialTiltVariationMomentRatio
public import NHBandPoisson.MeasureTotalVariationMapProduct
public import NHBandPoisson.QuadraticOpenEndpointDrift
public import NHBandPoisson.SpectralRotation

/-! A quantitative total-variation estimate for translations of the
scalar Gaussian used in the trace-shift decomposition. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace NHBandPoisson

theorem tvDist_gaussianReal_mean_le {σ : ℝ≥0} (hσ : 0 < σ) (a : ℝ) :
    tvDist (gaussianReal a σ) (gaussianReal 0 σ) ≤ Real.sqrt (Real.exp (a^2/(σ:ℝ))-1) := by
  let μ := gaussianReal 0 σ
  let p := a/(σ:ℝ)
  have hσ' : (σ:ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  have h₁ : Integrable (fun x : ℝ ↦ Real.exp (p*x)) μ := integrable_exp_mul_gaussianReal p
  have h₂ : Integrable (fun x : ℝ ↦ Real.exp (2*(p*x))) μ := by
    simpa only [mul_assoc] using integrable_exp_mul_gaussianReal (μ := 0) (v := σ) (2*p)
  have h := tvDist_tilted_le_sqrt_exp_moment_ratio μ h₁ h₂
  have hAssoc (x : ℝ) : 2*(p*x) = (2*p)*x := (mul_assoc 2 p x).symm
  simp_rw [hAssoc] at h
  change tvDist (μ.tilted (fun x : ℝ ↦ p*x)) μ ≤ Real.sqrt (mgf id μ (2*p)/(mgf id μ p)^2-1) at h
  rw [gaussianReal_tilted_linear 0 p σ, zero_add, show p*(σ:ℝ) = a from div_mul_cancel₀ _ hσ'] at h
  have hExp : Real.exp ((σ:ℝ)*(2*p)^2/2) / (Real.exp ((σ:ℝ)*p^2/2))^2 =
      Real.exp (a^2/(σ:ℝ)) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_sub]
    congr 1
    dsimp [p]
    field_simp [hσ']
    ring
  simpa only [μ, mgf_id_gaussianReal, zero_mul, zero_add, hExp] using h

theorem tvDist_circularGaussian_real_translate_le {σ : ℝ≥0} (hσ : 0 < σ) (a : ℝ) :
    tvDist ((circularGaussian σ).map (fun z ↦ z+(a:ℂ))) (circularGaussian σ) ≤
      Real.sqrt (Real.exp (a^2/(σ:ℝ))-1) := by
  let γ := gaussianReal 0 σ
  let γa := gaussianReal a σ
  let E := Complex.equivRealProdCLM.symm
  have he : Measurable E := E.continuous.measurable
  have hAdd : Measurable (fun z : ℂ ↦ z+(a:ℂ)) := measurable_id.add measurable_const
  have hR : Measurable (fun x : ℝ ↦ x+a) := measurable_id.add measurable_const
  have hPush : (circularGaussian σ).map (fun z ↦ z+(a:ℂ)) = (γa.prod γ).map E := by
    change ((γ.prod γ).map E).map (fun z ↦ z+(a:ℂ)) = _
    have hγa : γa = γ.map (fun x ↦ x+a) := by simp [γ,γa,gaussianReal_map_add_const]
    have hProd : γa.prod γ = (γ.prod γ).map (fun p : ℝ × ℝ ↦ (p.1+a,p.2)) := by
      change γa.prod γ = (γ.prod γ).map (Prod.map (fun x ↦ x+a) id)
      rw [hγa, ← Measure.map_prod_map γ γ hR measurable_id, Measure.map_id]
    have hPair : Measurable (fun p : ℝ × ℝ ↦ (p.1+a,p.2)) :=
      (measurable_fst.add measurable_const).prodMk measurable_snd
    rw [hProd, Measure.map_map hAdd he, Measure.map_map he hPair]
    congr 1
    funext p
    apply Complex.ext <;> simp [E]
  rw [hPush]
  change tvDist ((γa.prod γ).map E) ((γ.prod γ).map E) ≤ _
  refine (tvDist_map_le_of_measurable _ _ he).trans ?_
  have hSwap := tvDist_map_le_of_measurable (γ.prod γa) (γ.prod γ) measurable_swap
  rw [Measure.prod_swap, Measure.prod_swap, tvDist_prod_left_eq_of_probability] at hSwap
  exact hSwap.trans (tvDist_gaussianReal_mean_le hσ a)

theorem tvDist_circularGaussian_translate_le {σ : ℝ≥0} (hσ : 0 < σ) (a : ℂ) :
    tvDist ((circularGaussian σ).map (fun z ↦ z+a)) (circularGaussian σ) ≤
      Real.sqrt (Real.exp (‖a‖^2/(σ:ℝ))-1) := by
  by_cases ha : a = 0
  · simp [ha]
  let r := ‖a‖
  let c := a/(r:ℂ)
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr ha
  have hc : ‖c‖₊ = 1 := by
    apply NNReal.coe_injective
    change ‖c‖ = 1
    simp [c, r, Complex.norm_real, ha]
  have hcr : (r:ℂ)*c = a := by
    unfold c
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr]
  let γ := circularGaussian σ
  let T (z : ℂ) := z*c
  have hT : Measurable T := measurable_id.mul measurable_const
  have hR : Measurable (fun z : ℂ ↦ z+(r:ℂ)) := measurable_id.add measurable_const
  have hA : Measurable (fun z : ℂ ↦ z+a) := measurable_id.add measurable_const
  have hγ : γ.map T = γ := circularGaussian_map_mul_unit σ c hc
  have hShift : (γ.map (fun z ↦ z+(r:ℂ))).map T = γ.map (fun z ↦ z+a) := by
    rw [Measure.map_map hT hR, ← hγ, Measure.map_map hA hT]
    congr 1
    funext z
    simp only [Function.comp_apply,T,add_mul,hcr]
  have h := tvDist_map_le_of_measurable (γ.map (fun z ↦ z+(r:ℂ))) γ hT
  rw [hShift, hγ] at h
  exact h.trans (tvDist_circularGaussian_real_translate_le hσ r)

end NHBandPoisson

