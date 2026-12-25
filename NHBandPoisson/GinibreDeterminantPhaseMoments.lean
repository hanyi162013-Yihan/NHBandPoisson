module

public import NHBandPoisson.GinibreDeterminantPhaseError
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! A scalar determinant expansion gives fixed moments and a moment
error controlled by the small fluctuations and the mass of winding. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lintegral_pow_ginibreDeterminant_of_phase_expansion_le (μ : Measure Ω)
    (Z : Ω → ℂ) (u θ E : Ω → ℝ) (p : ℕ)
    (h : ∀ᵐ x ∂μ, ∃ r : ℂ, ‖r‖≤E x ∧ Z x=Complex.exp ((u x:ℂ)+Complex.I*(θ x:ℂ)+r)) :
    (∫⁻ x, ENNReal.ofReal (‖Z x‖^p) ∂μ)≤
      ∫⁻ x, ENNReal.ofReal (Real.exp ((p:ℝ)*(|u x|+E x))) ∂μ := by
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  obtain ⟨r,hr,hrZ⟩ := hx
  apply ENNReal.ofReal_le_ofReal
  rw [hrZ,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (ginibre_norm_exp_of_radial_phase_error_le _ _ _ hr) p

set_option maxHeartbeats 3300000 in
theorem lintegral_pow_ginibreDeterminant_error_of_phase_expansion_le (μ : Measure Ω)
    (Z : Ω → ℂ) (u θ E : Ω → ℝ) (hu : Measurable u) (hθ : Measurable θ) (hE : Measurable E)
    (hE₀ : ∀ x, 0≤E x) (p : ℕ) (hp : 0<p)
    (h : ∀ᵐ x ∂μ, ∃ r : ℂ, ‖r‖≤E x ∧ Z x=Complex.exp ((u x:ℂ)+Complex.I*(θ x:ℂ)+r)) :
    let α (x : Ω) := |u x|+E x
    (∫⁻ x, ENNReal.ofReal (‖Z x-1‖^p) ∂μ)≤ENNReal.ofReal ((2:ℝ)^(p-1))*
      (((∫⁻ x, ENNReal.ofReal ((α x)^(2*p)) ∂μ)^(1/2:ℝ))*
        ((∫⁻ x, ENNReal.ofReal (Real.exp ((2*(p:ℝ))*α x)) ∂μ)^(1/2:ℝ))+
        ENNReal.ofReal ((2:ℝ)^p)*μ {x | θ x≠0}) := by
  intro α
  let f (x : Ω) := ENNReal.ofReal ((α x)^p)
  let g (x : Ω) := ENNReal.ofReal (Real.exp ((p:ℝ)*α x))
  let Bad := {x | θ x≠0}
  let I : Ω → ℝ≥0∞ := Bad.indicator (fun _ ↦ ENNReal.ofReal ((2:ℝ)^p))
  let C := ENNReal.ofReal ((2:ℝ)^(p-1))
  have hα : ∀ x, 0≤α x := fun x ↦ add_nonneg (abs_nonneg _) (hE₀ x)
  have hm : Measurable α := ((continuous_abs.measurable.comp hu).add hE)
  have hf : Measurable f := (hm.pow_const _).ennreal_ofReal
  have hg : Measurable g := (Real.continuous_exp.measurable.comp (hm.const_mul _)).ennreal_ofReal
  have hBad : MeasurableSet Bad := (measurableSet_eq_fun hθ measurable_const).compl
  have hUpper : (∫⁻ x, ENNReal.ofReal (‖Z x-1‖^p) ∂μ)≤∫⁻ x, C*(f x*g x+I x) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [h] with x hx
    obtain ⟨r,hr,hrZ⟩ := hx
    let b : ℝ := if θ x=0 then 0 else 2
    have hb : 0≤b := by unfold b; split_ifs <;> norm_num
    have hI' : ENNReal.ofReal (b^p)=I x := by
      by_cases hz : θ x=0 <;> simp [b,I,Bad,hz,zero_pow hp.ne']
    have hfg : ENNReal.ofReal ((α x*Real.exp (α x))^p)=f x*g x := by
      rw [mul_pow,← Real.exp_nat_mul,ENNReal.ofReal_mul (pow_nonneg (hα x) _)]
    have hp' : ‖Z x-1‖^p≤(2:ℝ)^(p-1)*((α x*Real.exp (α x))^p+b^p) := by
      rw [hrZ]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (ginibre_norm_exp_sub_one_of_radial_phase_error_le _ _ _ hr) p).trans
        (add_pow_le (mul_nonneg (hα x) (Real.exp_nonneg _)) hb p)
    apply (ENNReal.ofReal_le_ofReal hp').trans_eq
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (pow_nonneg (mul_nonneg (hα x) (Real.exp_nonneg _)) _) (pow_nonneg hb _),hfg,hI']
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h₂ hf.aemeasurable hg.aemeasurable
  have hCS' : (∫⁻ x, f x*g x ∂μ)≤(∫⁻ x, (f x)^2 ∂μ)^(1/2:ℝ)*(∫⁻ x, (g x)^2 ∂μ)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,← one_div,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
      ENNReal.rpow_natCast] using hCS
  have hF (x : Ω) : (f x)^2=ENNReal.ofReal ((α x)^(2*p)) := by
    unfold f
    rw [← ENNReal.ofReal_pow (pow_nonneg (hα x) _),← pow_mul,mul_comm p 2]
  have hG (x : Ω) : (g x)^2=ENNReal.ofReal (Real.exp ((2*(p:ℝ))*α x)) := by
    unfold g
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  apply hUpper.trans
  have hC : C≠⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hC]
  have ht := lintegral_add_left (hf.mul hg) I (μ:=μ)
  change (∫⁻ x, f x*g x+I x ∂μ)=_ at ht
  rw [ht]
  unfold I
  rw [lintegral_indicator_const hBad]
  simp_rw [hF,hG] at hCS'
  exact mul_le_mul' le_rfl (add_le_add hCS' le_rfl)

end NHBandPoisson
