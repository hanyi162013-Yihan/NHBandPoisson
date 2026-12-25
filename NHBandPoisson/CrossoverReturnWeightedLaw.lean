module

public import NHBandPoisson.CrossoverPositiveReturnNormalization

/-! Weak convergence and square-integrable return weights yield weak
convergence of the normalized projected probability laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem integral_crossoverReturnWeight_pos (P : ProbabilityMeasure (X×ℝ))
    (hI : Integrable (Prod.snd : X×ℝ→ℝ) (P:Measure (X×ℝ)))
    (hPos : ∀ᵐ x : X×ℝ ∂(P:Measure (X×ℝ)),0<x.2) :
    0<∫ x : X×ℝ,x.2 ∂(P:Measure (X×ℝ)) := by
  rw [integral_pos_iff_support_of_nonneg_ae (hPos.mono fun _ hx ↦ hx.le) hI]
  have hS : Function.support (Prod.snd : X×ℝ→ℝ)=ᵐ[(P:Measure (X×ℝ))] univ :=
    hPos.mono fun x hx ↦ by simp [Function.mem_support,hx.ne']
  rw [measure_congr hS,measure_univ]
  exact zero_lt_one

def crossoverReturnWeightedLaw (P : ProbabilityMeasure (X×ℝ))
    (hI : Integrable (Prod.snd : X×ℝ→ℝ) (P:Measure (X×ℝ)))
    (hPos : ∀ᵐ x : X×ℝ ∂(P:Measure (X×ℝ)),0<x.2) : ProbabilityMeasure X := by
  let Z := ∫ x : X×ℝ,x.2 ∂(P:Measure (X×ℝ))
  have hZ : 0<Z := integral_crossoverReturnWeight_pos P hI hPos
  let Q := (P:Measure (X×ℝ)).withDensity (fun x ↦ ENNReal.ofReal (x.2/Z))
  have hQ : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hI.div_const Z)
        (hPos.mono fun _ hx ↦ (div_pos hx hZ).le),integral_div,div_self hZ.ne',ENNReal.ofReal_one]
  exact ProbabilityMeasure.map (⟨Q,hQ⟩ : ProbabilityMeasure (X×ℝ)) Prod.fst

theorem integral_crossoverReturnWeightedLaw (P : ProbabilityMeasure (X×ℝ))
    (hI : Integrable (Prod.snd : X×ℝ→ℝ) (P:Measure (X×ℝ)))
    (hPos : ∀ᵐ x : X×ℝ ∂(P:Measure (X×ℝ)),0<x.2)
    (f : BoundedContinuousFunction X ℂ) :
    (∫ x,f x ∂(crossoverReturnWeightedLaw P hI hPos : Measure X))=
      (∫ x : X×ℝ,(x.2:ℂ)*f x.1 ∂(P:Measure (X×ℝ)))/(∫ x : X×ℝ,(x.2:ℂ) ∂(P:Measure (X×ℝ))) := by
  let Z := ∫ x : X×ℝ,x.2 ∂(P:Measure (X×ℝ))
  have hZ : 0<Z := integral_crossoverReturnWeight_pos P hI hPos
  let d (x : X×ℝ) := ENNReal.ofReal (x.2/Z)
  have hd : Measurable d := (measurable_snd.div_const _).ennreal_ofReal
  change (∫ x,f x ∂((P:Measure (X×ℝ)).withDensity d).map Prod.fst)=_
  rw [integral_map measurable_fst.aemeasurable (f.continuous.aestronglyMeasurable),
    integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_complex_ofReal]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [hPos] with x hx
  change (ENNReal.ofReal (x.2/Z)).toReal • f x.1=((x.2:ℂ)*f x.1)/(Z:ℂ)
  rw [ENNReal.toReal_ofReal (div_nonneg hx.le hZ.le),Complex.real_smul,Complex.ofReal_div,div_mul_eq_mul_div]

theorem tendsto_crossoverReturnWeightedLaw
    {P : ℕ→ProbabilityMeasure (X×ℝ)} {Q : ProbabilityMeasure (X×ℝ)}
    (h : Tendsto P atTop (𝓝 Q)) {K : ℝ}
    (hK : ∀ᶠ n in atTop,Integrable (fun x : X×ℝ ↦ x.2^2) (P n:Measure (X×ℝ)) ∧
      (∫ x : X×ℝ,x.2^2 ∂(P n:Measure (X×ℝ)))≤K)
    (hP : ∀ n,Integrable (Prod.snd : X×ℝ→ℝ) (P n:Measure (X×ℝ)))
    (hP₀ : ∀ n,∀ᵐ x : X×ℝ ∂(P n:Measure (X×ℝ)),0<x.2)
    (hQ : Integrable (Prod.snd : X×ℝ→ℝ) (Q:Measure (X×ℝ)))
    (hQ₀ : ∀ᵐ x : X×ℝ ∂(Q:Measure (X×ℝ)),0<x.2) :
    Tendsto (fun n ↦ crossoverReturnWeightedLaw (P n) (hP n) (hP₀ n)) atTop
      (𝓝 (crossoverReturnWeightedLaw Q hQ hQ₀)) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  simp_rw [integral_crossoverReturnWeightedLaw]
  exact tendsto_crossoverReturnNormalizedTest_of_pos h hK hQ₀ f

end NHBandPoisson
