module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A negative expected logarithm produces a strictly contracting
positive fractional moment. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem expSlope_norm_le {s p x : ℝ} (hs : 0<s) (hp : 0<p) (hp' : p≤s/2) :
    ‖(Real.exp (p*x)-1)/p‖≤‖x‖+(2/s)*Real.exp (s*x) := by
  have hX : 0≤(2/s)*Real.exp (s*x) := by positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
  by_cases hx : x≤0
  · have hE : Real.exp (p*x)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le hx)
    rw [abs_of_nonpos (sub_nonpos.mpr hE),Real.norm_of_nonpos hx]
    have h := Real.add_one_le_exp (p*x)
    have h' : -(Real.exp (p*x)-1)/p≤ -x := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  · have hx0 : 0<x := lt_of_not_ge hx
    have hE : 1≤Real.exp (p*x) := Real.one_le_exp_iff.mpr (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hE)]
    have h₁ : (Real.exp (p*x)-1)/p≤x*Real.exp (p*x) := by
      apply (div_le_iff₀ hp).mpr
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(p*x))) (Real.exp_nonneg (p*x))
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
      nlinarith
    have hxE : x≤(2/s)*Real.exp ((s/2)*x) := by
      have h := Real.add_one_le_exp ((s/2)*x)
      have h' := mul_le_mul_of_nonneg_left (show (s/2)*x≤Real.exp ((s/2)*x) by linarith)
        (by positivity : 0≤2/s)
      have he : (2/s)*((s/2)*x)=x := by field_simp [hs.ne']
      rwa [he] at h'
    have h₂ : x*Real.exp (p*x)≤(2/s)*Real.exp (s*x) := by
      calc
        _ ≤ ((2/s)*Real.exp ((s/2)*x))*Real.exp (p*x) :=
          mul_le_mul_of_nonneg_right hxE (Real.exp_nonneg _)
        _ = (2/s)*Real.exp ((s/2)*x+p*x) := by rw [mul_assoc,← Real.exp_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    exact le_trans (h₁.trans h₂) (le_add_of_nonneg_left (norm_nonneg _))

theorem tendsto_expSlope_right (x : ℝ) :
    Tendsto (fun p : ℝ ↦ (Real.exp (p*x)-1)/p) (𝓝[>] 0) (𝓝 x) := by
  have h : HasDerivAt (fun p : ℝ ↦ Real.exp (p*x)) x 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const x).exp
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp h).2
  have he : slope (fun p : ℝ ↦ Real.exp (p*x)) 0=(fun p : ℝ ↦ (Real.exp (p*x)-1)/p) := by
    funext p
    simp only [slope_def_field,zero_mul,Real.exp_zero,sub_zero]
  rwa [he] at ht

theorem exists_smallPower_exponentialMean_lt_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Measurable f) (hI : Integrable f μ)
    {s : ℝ} (hs : 0<s) (hExp : Integrable (fun a ↦ Real.exp (s*f a)) μ)
    (hNeg : (∫ a, f a ∂μ)<0) :
    ∃ p : ℝ, 0<p ∧ p≤s/2 ∧ (∫ a, Real.exp (p*f a) ∂μ)<1 := by
  let l := 𝓝[>] (0:ℝ)
  let G (p : ℝ) (a : X) := (Real.exp (p*f a)-1)/p
  let B (a : X) := ‖f a‖+(2/s)*Real.exp (s*f a)
  have hB : Integrable B μ := hI.norm.add (hExp.const_mul _)
  have hMeas (p : ℝ) : Measurable (G p) :=
    ((Real.measurable_exp.comp (hf.const_mul p)).sub_const 1).div_const p
  have hp : ∀ᶠ p in l, 0<p ∧ p≤s/2 := by
    have h₁ : ∀ᶠ p in l, 0<p := self_mem_nhdsWithin
    have h₂ : ∀ᶠ p in l, p<s/2 := nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    exact h₁.and (h₂.mono fun _ h ↦ h.le)
  have hBound : ∀ᶠ p in l, ∀ᵐ a ∂μ, ‖G p a‖≤B a :=
    hp.mono fun _ h ↦ Filter.Eventually.of_forall fun _ ↦ expSlope_norm_le hs h.1 h.2
  have hLimit : Tendsto (fun p ↦ ∫ a, G p a ∂μ) l (𝓝 (∫ a, f a ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence B
      (Filter.Eventually.of_forall fun p ↦ (hMeas p).aestronglyMeasurable)
      hBound hB (Filter.Eventually.of_forall fun a ↦ tendsto_expSlope_right (f a))
  have hN : ∀ᶠ p in l, (∫ a, G p a ∂μ)<0 := hLimit (Iio_mem_nhds hNeg)
  obtain ⟨p,hpI,hpN⟩ := (hp.and hN).exists
  refine ⟨p,hpI.1,hpI.2,?_⟩
  have hG : Integrable (G p) μ := hB.mono' (hMeas p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ expSlope_norm_le hs hpI.1 hpI.2)
  have he : (fun a ↦ Real.exp (p*f a)) = fun a ↦ p*G p a+1 := by
    funext a
    unfold G
    field_simp [hpI.1.ne']
    ring
  rw [he,integral_add (hG.const_mul p) (integrable_const 1),integral_const_mul,integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  linarith [mul_neg_of_pos_of_neg hpI.1 hpN]

end NHBandPoisson
