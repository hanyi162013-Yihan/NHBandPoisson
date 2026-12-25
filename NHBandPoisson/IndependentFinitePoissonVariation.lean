module

public import NHBandPoisson.PoissonRareOneStateVariation

/-! Quantitative Poisson approximation of the entire configuration
of independent samples, with positions retained. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

open PlanarVagueMeasure

noncomputable section

variable {I : Type*} [Fintype I] {Ω : I→Type*} [∀ i,MeasurableSpace (Ω i)]

/-- The law of the sum of the finite point configurations of the independent samples. -/
def independentConfigurationLaw (μ : ∀ i,Measure (Ω i)) (X : ∀ i,Ω i→State) :
    Measure PlanarVagueMeasure :=
  (Measure.pi μ).map (fun ω ↦ finiteSum (fun i ↦ configuration (X i (ω i))))

set_option maxHeartbeats 1400000 in
theorem abs_independentConfigurationLaw_sub_oneHitPoisson_le
    (μ : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (μ i)] (X : ∀ i,Ω i→State)
    (hX : ∀ i,Measurable (X i)) (hPad : ∀ i ω,padState (X i ω)=X i ω)
    {S : Set PlanarVagueMeasure} (hS : MeasurableSet S) :
    let σ (i : I) := oneHitIntensity (μ i) (X i)
    |(independentConfigurationLaw μ X).real S-(law (∑ i,σ i):Measure PlanarVagueMeasure).real S|≤
      ∑ i,((μ i).real {ω | 2≤(X i ω).1}+((σ i) univ).toReal^2) := by
  intro σ
  let P (i : I) := (μ i).map (X i)
  let Q (i : I) := paddedStateLaw (σ i)
  let G (p : I→State) := finiteSum (fun i ↦ configuration (p i))
  have hG : Continuous G := continuous_finiteSum.comp
    (continuous_pi fun i ↦ continuous_configuration.comp (continuous_apply i))
  let : ∀ i,IsProbabilityMeasure (P i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  let : ∀ i,IsProbabilityMeasure (Q i) := fun i ↦ inferInstanceAs (IsProbabilityMeasure (paddedStateLaw (σ i)))
  have hMP : MeasurePreserving (fun ω i ↦ X i (ω i)) (Measure.pi μ) (Measure.pi P) :=
    measurePreserving_pi μ P (fun i ↦ ⟨hX i,rfl⟩)
  have hPQ : independentConfigurationLaw μ X=(Measure.pi P).map G := by
    unfold independentConfigurationLaw
    rw [← hMP.map_eq,Measure.map_map hG.measurable hMP.measurable]
    rfl
  have hPadMap : MeasurePreserving (fun p : I→State ↦ fun i ↦ padState (p i))
      (Measure.pi (fun i ↦ stateLaw (σ i))) (Measure.pi Q) :=
    measurePreserving_pi _ _ (fun _ ↦ ⟨measurable_padState,rfl⟩)
  have hPoisson : (law (∑ i,σ i):Measure PlanarVagueMeasure)=(Measure.pi Q).map G := by
    rw [law_finsetSum_eq_map_state_finiteSum,← hPadMap.map_eq,Measure.map_map hG.measurable hPadMap.measurable]
    congr 1
    funext p
    change finiteSum (fun i ↦ configuration (p i))=finiteSum (fun i ↦ configuration (padState (p i)))
    simp only [configuration_padState]
  rw [hPQ,hPoisson,measureReal_def,measureReal_def,
    Measure.map_apply hG.measurable hS,Measure.map_apply hG.measurable hS]
  exact abs_pi_measureReal_sub_le_sum P Q _
    (fun i T hT ↦ abs_map_sub_paddedStateLaw_le (μ i) (hX i) (hPad i) hT)
    (hS.preimage hG.measurable)

theorem abs_independentConfigurationLaw_sub_Poisson_le_of_intensity
    (μ : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (μ i)] (X : ∀ i,Ω i→State)
    (hX : ∀ i,Measurable (X i)) (hPad : ∀ i ω,padState (X i ω)=X i ω)
    (τ : I→Measure ℂ) [∀ i,IsFiniteMeasure (τ i)] (hτ : ∀ i,oneHitIntensity (μ i) (X i)≤τ i)
    {S : Set PlanarVagueMeasure} (hS : MeasurableSet S) :
    let σ (i : I) := oneHitIntensity (μ i) (X i)
    |(independentConfigurationLaw μ X).real S-(law (∑ i,τ i):Measure PlanarVagueMeasure).real S|≤
      (∑ i,((μ i).real {ω | 2≤(X i ω).1}+((σ i) univ).toReal^2))+
        (∑ i,(((τ i) univ).toReal-((σ i) univ).toReal)) := by
  intro σ
  have hσ : (∑ i,σ i)≤∑ i,τ i := Finset.sum_le_sum fun i _ ↦ hτ i
  have hVar := abs_law_measureReal_sub_le_of_intensity_le hσ S hS
  rw [abs_sub_comm,Measure.finsetSum_apply _ _ _,Measure.finsetSum_apply _ _ _,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (τ i) _),
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (σ i) _),← Finset.sum_sub_distrib] at hVar
  exact (abs_sub_le _ ((law (∑ i,σ i):Measure PlanarVagueMeasure).real S) _).trans
    (add_le_add (abs_independentConfigurationLaw_sub_oneHitPoisson_le μ X hX hPad hS) hVar)

end

end NHBandPoisson.FinitePlanarPoisson
