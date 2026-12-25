module

public import NHBandPoisson.CrossoverReturnWeightedLaw

/-! The unnormalized return-weighted projection converges in the weak
topology, including its total mass. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
def crossoverFiniteReturnWeightedProjection (P : ProbabilityMeasure (X×ℝ))
    (hI : Integrable (Prod.snd : X×ℝ→ℝ) (P:Measure (X×ℝ))) : FiniteMeasure X :=
  let d (x : X×ℝ) := ENNReal.ofReal x.2
  let μ := (P:Measure (X×ℝ)).withDensity d
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hI.2
  ⟨μ.map Prod.fst,inferInstance⟩

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem lintegral_crossoverFiniteReturnWeightedProjection (P : ProbabilityMeasure (X×ℝ))
    (hI : Integrable (Prod.snd : X×ℝ→ℝ) (P:Measure (X×ℝ))) (f : X→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x,f x ∂(crossoverFiniteReturnWeightedProjection P hI:Measure X))=
      ∫⁻ x : X×ℝ,ENNReal.ofReal x.2*f x.1 ∂(P:Measure (X×ℝ)) := by
  let d (x : X×ℝ) := ENNReal.ofReal x.2
  have hd : Measurable d := measurable_snd.ennreal_ofReal
  have hf' : Measurable (fun x : X×ℝ ↦ f x.1) := hf.comp measurable_fst
  change (∫⁻ x,f x ∂((P:Measure (X×ℝ)).withDensity d).map Prod.fst)=_
  rw [lintegral_map hf measurable_fst,lintegral_withDensity_eq_lintegral_mul _ hd hf']
  rfl

theorem integral_crossoverFiniteReturnWeightedProjection (P : ProbabilityMeasure (X×ℝ))
    (hI : Integrable (Prod.snd : X×ℝ→ℝ) (P:Measure (X×ℝ)))
    (hP : ∀ᵐ x : X×ℝ ∂(P:Measure (X×ℝ)),0≤x.2) (f : BoundedContinuousFunction X ℂ) :
    (∫ x,f x ∂(crossoverFiniteReturnWeightedProjection P hI : Measure X))=
      ∫ x : X×ℝ,(x.2:ℂ)*f x.1 ∂(P:Measure (X×ℝ)) := by
  let d (x : X×ℝ) := ENNReal.ofReal x.2
  have hd : Measurable d := measurable_snd.ennreal_ofReal
  change (∫ x,f x ∂((P:Measure (X×ℝ)).withDensity d).map Prod.fst)=_
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hP] with x hx
  change (ENNReal.ofReal x.2).toReal • f x.1=(x.2:ℂ)*f x.1
  rw [ENNReal.toReal_ofReal hx,Complex.real_smul]

theorem crossoverFiniteReturnWeightedProjection_ne_zero (P : ProbabilityMeasure (X×ℝ))
    (hI : Integrable (Prod.snd : X×ℝ→ℝ) (P:Measure (X×ℝ)))
    (hP : ∀ᵐ x : X×ℝ ∂(P:Measure (X×ℝ)),0<x.2) :
    crossoverFiniteReturnWeightedProjection P hI≠0 := by
  intro h
  have H := integral_crossoverFiniteReturnWeightedProjection P hI
    (hP.mono fun _ hx ↦ hx.le) (BoundedContinuousFunction.const X (1:ℂ))
  rw [h] at H
  change (∫ _ : X,(1:ℂ) ∂(0:Measure X))=_ at H
  simp only [integral_zero_measure,BoundedContinuousFunction.const_apply,mul_one,integral_complex_ofReal] at H
  exact (Complex.ofReal_ne_zero.mpr (integral_crossoverReturnWeight_pos P hI hP).ne') H.symm

theorem tendsto_crossoverFiniteReturnWeightedProjection
    {P : ℕ→ProbabilityMeasure (X×ℝ)} {Q : ProbabilityMeasure (X×ℝ)}
    (h : Tendsto P atTop (𝓝 Q)) {K : ℝ}
    (hK : ∀ᶠ n in atTop,Integrable (fun x : X×ℝ ↦ x.2^2) (P n:Measure (X×ℝ)) ∧
      (∫ x : X×ℝ,x.2^2 ∂(P n:Measure (X×ℝ)))≤K)
    (hP : ∀ n,Integrable (Prod.snd : X×ℝ→ℝ) (P n:Measure (X×ℝ)))
    (hP₀ : ∀ n,∀ᵐ x : X×ℝ ∂(P n:Measure (X×ℝ)),0≤x.2)
    (hQ₀ : ∀ᵐ x : X×ℝ ∂(Q:Measure (X×ℝ)),0≤x.2) :
    ∃ hQ : Integrable (Prod.snd : X×ℝ→ℝ) (Q:Measure (X×ℝ)),
      Tendsto (fun n ↦ crossoverFiniteReturnWeightedProjection (P n) (hP n)) atTop
        (𝓝 (crossoverFiniteReturnWeightedProjection Q hQ)) := by
  have hI : Integrable (fun x : X×ℝ ↦ (x.2:ℂ)) (Q:Measure (X×ℝ)) := by
    simpa only [BoundedContinuousFunction.const_apply,mul_one] using
      (integrable_and_tendsto_crossoverReturnWeightedTest h hK (BoundedContinuousFunction.const X (1:ℂ))).1
  refine ⟨hI.re,(FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr fun f ↦ ?_⟩
  rw [integral_crossoverFiniteReturnWeightedProjection Q _ hQ₀]
  exact (integrable_and_tendsto_crossoverReturnWeightedTest h hK f).2.congr
    (fun n ↦ (integral_crossoverFiniteReturnWeightedProjection (P n) (hP n) (hP₀ n) f).symm)

end NHBandPoisson
