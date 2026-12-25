module

public import NHBandPoisson.CrossoverSourceJointWeightedTests

/-! A nonzero finite-measure path limit can be normalized without
changing the limiting bounded tests beyond the mass factor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace NHBandPoisson

set_option maxHeartbeats 5300000 in
theorem exists_crossoverNormalizedPathMeasure_of_finite_tests
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,Nonempty (Ω n)]
    {X : Type*} [Nonempty X] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ∀ n,Measure (Ω n)) (p : ∀ n,Ω n→X) (hp : ∀ n,Measurable (p n))
    (hFin : ∀ᶠ n in atTop,μ n univ<⊤) {Q : FiniteMeasure X} (hQ : Q≠0)
    (hTests : ∀ f : X→ᵇℂ,Tendsto (fun n ↦ ∫ x,f (p n x) ∂μ n) atTop
      (𝓝 (∫ x,f x ∂(Q:Measure X)))) :
    ∃ P : ℕ→ProbabilityMeasure X,Tendsto P atTop (𝓝 Q.normalize) ∧
      Tendsto (fun n ↦ (μ n).real univ) atTop (𝓝 (Q.mass:ℝ)) ∧
      ∀ᶠ n in atTop,∀ f : X→ℂ,Measurable f →
        (∫ x,f (p n x) ∂μ n)=((μ n).real univ:ℂ)*(∫ y,f y ∂(P n:Measure X)) := by
  classical
  have hQmass : (Q:Measure X).real univ=(Q.mass:ℝ) := by
    rw [measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  have hMass : Tendsto (fun n ↦ (μ n).real univ) atTop (𝓝 (Q.mass:ℝ)) := by
    have hOne : Tendsto (fun n ↦ (((μ n).real univ:ℝ):ℂ)) atTop (𝓝 (((Q.mass:ℝ):ℂ))) := by
      simpa only [BoundedContinuousFunction.const_apply,integral_const,Complex.real_smul,mul_one,hQmass]
        using hTests (BoundedContinuousFunction.const X (1:ℂ))
    have h := Complex.continuous_re.continuousAt.tendsto.comp hOne
    change Tendsto (fun n ↦ (((μ n).real univ:ℝ):ℂ).re) atTop (𝓝 (((Q.mass:ℝ):ℂ)).re) at h
    simpa only [Complex.ofReal_re] using h
  have hq₀ : 0<Q.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff Q).mpr hQ)
  have hq : 0<(Q.mass:ℝ) := by exact_mod_cast hq₀
  have hN₀ := hMass.eventually_const_lt hq
  let P (n : ℕ) : ProbabilityMeasure X :=
    if hn : μ n univ<⊤ then
      ProbabilityMeasure.map (FiniteMeasure.normalize (⟨μ n,⟨hn⟩⟩ : FiniteMeasure (Ω n))) (p n)
    else Q.normalize
  have hP : ∀ᶠ n in atTop,∀ f : X→ℂ,Measurable f →
      (∫ x,f (p n x) ∂μ n)=((μ n).real univ:ℂ)*(∫ y,f y ∂(P n:Measure X)) := by
    filter_upwards [hFin,hN₀] with n hn hMass₀ f hf
    let : IsFiniteMeasure (μ n) := ⟨hn⟩
    let μ₀ : FiniteMeasure (Ω n) := ⟨μ n,inferInstance⟩
    have hnP : (P n:Measure X)=Measure.map (p n) (μ₀.normalize:Measure (Ω n)) := by
      simp only [P,dite_eq_left hn,μ₀]
      exact ProbabilityMeasure.toMeasure_map μ₀.normalize
    rw [hnP,integral_map (hp n).aemeasurable hf.aestronglyMeasurable]
    have hMeasure : (μ₀:Measure (Ω n))=(μ₀.mass:ℝ≥0∞) • (μ₀.normalize:Measure (Ω n)) :=
      congrArg (fun B : FiniteMeasure (Ω n) ↦ (B:Measure (Ω n))) μ₀.self_eq_mass_smul_normalize
    conv_lhs => rw [show μ n=(μ₀:Measure (Ω n)) from rfl,hMeasure]
    rw [integral_smul_measure,Complex.real_smul,ENNReal.coe_toReal]
    rfl
  refine ⟨P,?_,hMass,hP⟩
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hMass
  have hnz : ((Q.mass:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hRatio := (hTests f).div hC hnz
  have hLimit : (∫ x,f x ∂(Q:Measure X))/((Q.mass:ℝ):ℂ)=(∫ x,f x ∂(Q.normalize:Measure X)) := by
    have hMeasure : (Q:Measure X)=(Q.mass:ℝ≥0∞) • (Q.normalize:Measure X) :=
      congrArg (fun B : FiniteMeasure X ↦ (B:Measure X)) Q.self_eq_mass_smul_normalize
    rw [hMeasure,integral_smul_measure,Complex.real_smul,ENNReal.coe_toReal,mul_comm,
      mul_div_cancel_right₀ _ hnz]
  rw [hLimit] at hRatio
  refine hRatio.congr' ?_
  filter_upwards [hP,hN₀] with n hn hm
  change (∫ x,f (p n x) ∂μ n)/((μ n).real univ:ℂ)=(∫ x,f x ∂(P n:Measure X))
  rw [hn f f.continuous.measurable,mul_comm,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hm.ne')]

end NHBandPoisson
