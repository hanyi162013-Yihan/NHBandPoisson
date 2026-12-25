module

public import NHBandPoisson.ConditionedObservationLaw

/-! Weak convergence passes through conditioning when a common bounded
continuous function agrees with the event indicator on the laws. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_conditionedIdentityLaw_of_common_continuous_indicator
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (P : ℕ→ProbabilityMeasure X) (Q : ProbabilityMeasure X) (h : Tendsto P atTop (𝓝 Q))
    {E : Set X} (hE : MeasurableSet E) (w : BoundedContinuousFunction X ℝ)
    (hP : ∀ n,∀ᵐ x ∂(P n:Measure X),w x=E.indicator (1:X→ℝ) x)
    (hQ : ∀ᵐ x ∂(Q:Measure X),w x=E.indicator (1:X→ℝ) x)
    (hPos : 0<(Q:Measure X).real E) :
    Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure X) measurable_id E) atTop
      (𝓝 (conditionedObservationLaw (Q : Measure X) measurable_id E)) := by
  have hW (μ : Measure X) (hμ : ∀ᵐ x ∂μ,w x=E.indicator (1:X→ℝ) x)
      (F : BoundedContinuousFunction X ℝ) :
      (∫ x,(w*F) x ∂μ)=∫ x in E,F x ∂μ := by
    rw [← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hμ] with x hx
    rw [BoundedContinuousFunction.mul_apply,hx]
    by_cases hxE : x∈E
    · rw [indicator_of_mem hxE,indicator_of_mem hxE,Pi.one_apply,one_mul]
    · rw [indicator_of_notMem hxE,indicator_of_notMem hxE,zero_mul]
  have hNum (F : BoundedContinuousFunction X ℝ) :
      Tendsto (fun n ↦ ∫ x in E,F x ∂(P n:Measure X)) atTop
        (𝓝 (∫ x in E,F x ∂(Q:Measure X))) := by
    have hWlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (w*F)
    have he (n : ℕ) := hW (P n : Measure X) (hP n) F
    rw [hW (Q:Measure X) hQ F] at hWlim
    exact hWlim.congr' (Eventually.of_forall he)
  have hDen : Tendsto (fun n ↦ (P n:Measure X).real E) atTop (𝓝 ((Q:Measure X).real E)) := by
    have h₁ (x : X) : (1 : BoundedContinuousFunction X ℝ) x=1 := rfl
    have hh := hNum 1
    simp_rw [h₁,setIntegral_const,smul_eq_mul,mul_one] at hh
    exact hh
  have hEv : ∀ᶠ n in atTop,(P n:Measure X) E≠0 :=
    ((tendsto_order.mp hDen).1 0 hPos).mono fun _ hp h0 ↦ hp.ne' (by simp [measureReal_def,h0])
  have hQ₀ : (Q:Measure X) E≠0 := fun hh ↦ hPos.ne' (by simp [measureReal_def,hh])
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have hI (S : ProbabilityMeasure X) (hS : (S:Measure X) E≠0) :
      (∫ x,F x ∂conditionedObservationLaw (S:Measure X) measurable_id E)=
        (∫ x in E,F x ∂(S:Measure X))/(S:Measure X).real E := by
    change (∫ x,F x ∂(conditionedObservationLaw (S:Measure X) measurable_id E : Measure X))=_
    rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hS,Measure.map_id,ProbabilityTheory.cond,
      integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]
    rfl
  change Tendsto (fun n ↦ ∫ x,F x ∂conditionedObservationLaw (P n:Measure X) measurable_id E)
    atTop (𝓝 (∫ x,F x ∂conditionedObservationLaw (Q:Measure X) measurable_id E))
  rw [hI Q hQ₀]
  refine ((hNum F).div hDen hPos.ne').congr' ?_
  filter_upwards [hEv] with n hn
  exact (hI (P n) hn).symm

end NHBandPoisson
