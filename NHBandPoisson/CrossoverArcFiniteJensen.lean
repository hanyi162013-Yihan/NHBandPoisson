module

public import NHBandPoisson.CrossoverCircleProbability
public import NHBandPoisson.CrossoverDiskCountJensen

/-! Jensen's inequality on the whole finite root measure controls a
mean companion count by an integrated circle moment. -/

@[expose] public noncomputable section

open MeasureTheory Metric Real
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_le_log_circleMoment_finiteMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P C R : ℝ} (hP : 0<P) (hMass : μ Set.univ=ENNReal.ofReal P) (hC : 0<C) (hR : 0<R)
    (g : Ω→ℝ) (hg : Measurable g) (hg₀ : ∀ᵐ x ∂μ,0≤g x)
    (F : Ω × ℂ→ℝ) (hF : Measurable F)
    (hCont : ∀ x,Continuous (fun z ↦ F (x,z))) (hNonneg : ∀ x z,0≤F (x,z))
    (hPoint : ∀ᵐ x ∂μ,Real.exp (g x)≤circleAverage (fun z ↦ F (x,z)) 0 R)
    (hCircle : ∀ z∈sphere (0:ℂ) R,(∫⁻ x,ENNReal.ofReal (F (x,z)) ∂μ)≤ENNReal.ofReal C) :
    (∫⁻ x,ENNReal.ofReal (g x) ∂μ)≤ENNReal.ofReal (P*Real.log (C/P)) := by
  let ν := (ENNReal.ofReal P)⁻¹ • μ
  have hP₀ : ENNReal.ofReal P≠0 := (ENNReal.ofReal_pos.mpr hP).ne'
  have : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,hMass,ENNReal.inv_mul_cancel hP₀ ENNReal.ofReal_ne_top]⟩
  have hPt : ∀ᵐ x ∂ν,Real.exp (g x)≤circleAverage (fun z ↦ F (x,z)) 0 R :=
    hPoint.filter_mono (Measure.ae_mono' Measure.smul_absolutelyContinuous)
  have hCi (z : ℂ) (hz : z∈sphere (0:ℂ) R) :
      (∫⁻ x,ENNReal.ofReal (F (x,z)) ∂ν)≤ENNReal.ofReal (C/P) := by
    rw [lintegral_smul_measure,smul_eq_mul,ENNReal.ofReal_div_of_pos hP,div_eq_mul_inv,mul_comm]
    exact mul_le_mul' (hCircle z hz) le_rfl
  have hExp := lintegral_le_of_le_circleAverage hR hF hCont hNonneg hPt hCi
  have hI : Integrable (fun x ↦ Real.exp (g x)) ν :=
    (lintegral_ofReal_ne_top_iff_integrable (Real.continuous_exp.measurable.comp hg).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hExp)
  have hG₀ : 0≤ᵐ[ν] g := hg₀.filter_mono (Measure.ae_mono' Measure.smul_absolutelyContinuous)
  have hLog := crossover_integral_logCount_le_log_integral hg.aestronglyMeasurable hG₀ hI
    (ae_of_all _ fun _ ↦ le_rfl)
  have hMeanExp : (∫ x,Real.exp (g x) ∂ν)≤C/P := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)] at hExp
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hC.le hP.le)).mp hExp
  have hMeanPos : 0<∫ x,Real.exp (g x) ∂ν := by
    have h := integral_mono_ae (integrable_const (1:ℝ)) hI
      (hG₀.mono fun x hx ↦ Real.one_le_exp_iff.mpr hx)
    exact zero_lt_one.trans_le (by simpa using h)
  have hInt : Integrable g ν := hI.mono' hg.aestronglyMeasurable (by
    filter_upwards [hG₀] with x hx
    exact (Real.norm_of_nonneg hx).trans_le (by linarith only [Real.add_one_le_exp (g x)]))
  have hL := ENNReal.ofReal_le_ofReal (hLog.trans (Real.log_le_log hMeanPos hMeanExp))
  rw [ofReal_integral_eq_lintegral_ofReal hInt hG₀] at hL
  have hScale : (∫⁻ x,ENNReal.ofReal (g x) ∂μ)=ENNReal.ofReal P*(∫⁻ x,ENNReal.ofReal (g x) ∂ν) := by
    rw [lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hP₀ ENNReal.ofReal_ne_top,one_mul]
  rw [hScale,ENNReal.ofReal_mul hP.le]
  exact mul_le_mul' le_rfl hL


theorem lintegral_natCount_le_log_circleMoment_finiteMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P C a R : ℝ} (hP : 0<P) (hMass : μ Set.univ=ENNReal.ofReal P)
    (hC : 0<C) (ha : 0<a) (hR : 0<R) (N : Ω→ℕ) (hN : Measurable N)
    (F : Ω × ℂ→ℝ) (hF : Measurable F)
    (hCont : ∀ x,Continuous (fun z ↦ F (x,z))) (hNonneg : ∀ x z,0≤F (x,z))
    (hPoint : ∀ᵐ x ∂μ,Real.exp (a*(N x:ℝ))≤circleAverage (fun z ↦ F (x,z)) 0 R)
    (hCircle : ∀ z∈sphere (0:ℂ) R,(∫⁻ x,ENNReal.ofReal (F (x,z)) ∂μ)≤ENNReal.ofReal C) :
    (∫⁻ x,(N x:ℝ≥0∞) ∂μ)≤ENNReal.ofReal (P*(Real.log (C/P)/a)) := by
  let g (x : Ω) := a*(N x:ℝ)
  have hg : Measurable g :=
    measurable_const.mul ((Measurable.of_discrete (f:=fun n : ℕ ↦ (n:ℝ))).comp hN)
  have h := lintegral_le_log_circleMoment_finiteMeasure μ hP hMass hC hR g hg
    (ae_of_all _ fun _ ↦ mul_nonneg ha.le (Nat.cast_nonneg _)) F hF hCont hNonneg hPoint hCircle
  have hLe : ENNReal.ofReal a*(∫⁻ x,(N x:ℝ≥0∞) ∂μ)≤ENNReal.ofReal (P*Real.log (C/P)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simpa only [g,ENNReal.ofReal_mul ha.le,ENNReal.ofReal_natCast] using h
  rw [mul_comm] at hLe
  have hDiv := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr hLe
  rw [← ENNReal.ofReal_div_of_pos ha] at hDiv
  simpa only [mul_div_assoc] using hDiv

end NHBandPoisson
