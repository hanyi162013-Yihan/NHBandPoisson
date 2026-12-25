module

public import NHBandPoisson.PhysicalBarycenterCountVariation
public import NHBandPoisson.FiniteMeasureAllocationKernel

/-! The same finite-vector count convergence holds after conditioning
on a fixed total in a positive-area spectral window. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NHBandPoisson

private theorem conditionedObservationLaw_eq_normalized
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {F : X→Y} (hF : Measurable F) (E : Set X) :
    conditionedObservationLaw μ hF E=observationLaw (normalizeMeasureOr μ (μ.restrict E)) hF := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  by_cases h : μ E=0
  · simp [conditionedObservationLaw,normalizeMeasureOr,h]
  · rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hF h]
    change (cond μ E).map F=(normalizeMeasureOr μ (μ.restrict E)).map F
    rw [normalizeMeasureOr,Measure.restrict_apply_univ,ite_eq_right h,ProbabilityTheory.cond,
      ProbabilityTheory.cond,Measure.restrict_univ,Measure.restrict_apply_univ]

universe u

def BulkPeriodicBarycenterConditionedCountVariationLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,0<volume.real B → ∀ m : ℕ,
        ∀ (I : Type u) [Fintype I],∀ D : I→Set OrientedBarycenterPoint,(∀ i,MeasurableSet (D i)) →
          (∀ i (b : Bool),(boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))
            {x | (b,x)∈frontier (D i)}=0) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let E n := {A : BandMatrix (W n) (L n) | scaledBandWindowCount (s n) (z n) B A=m}
          let μ n := normalizeMeasureOr (matrixLaw (W n) (L n)) ((matrixLaw (W n) (L n)).restrict (E n))
          let ν := Measure.infinitePi (fun _ : ℕ ↦ (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ)))
          TendstoUniformly (fun n S ↦ ((μ n).map
            (fun A i ↦ periodicBarycenterCount (s n) (z n) B (D i) A)).real S)
            (fun S ↦ (ν.map (fun x i ↦ barycenterPoissonCount (D i) (m,x))).real S) atTop

theorem bulkPeriodicBarycenterConditionedCountVariationLimit_of_weak
    (h : BulkPeriodicBarycenterConditionedWeakLawLimit) :
    BulkPeriodicBarycenterConditionedCountVariationLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m I _ D hD hNull s E μ ν
  have hLaws := h δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m
  let G (x : ℕ→ℂ×ℝ) := barycenterPoissonObservation (m,x)
  have hG : Measurable G :=
    (continuous_barycenterPoissonObservation.comp (continuous_const.prodMk continuous_id)).measurable
  have hQ : (observationLaw ν hG : Measure BarycenterObservation).InnerRegularWRT IsCompact IsOpen :=
    boundedWindowBarycenterFixedCountLaw_innerRegular B hBb m
  have hLaw : Tendsto (fun n ↦ observationLaw (μ n) (measurable_periodicBarycenterObservation (s n) (z n) hB))
      atTop (𝓝 (observationLaw ν hG)) := by
    change Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_periodicBarycenterObservation (s n) (z n) hB) (E n)) atTop (𝓝 (observationLaw ν hG)) at hLaws
    simpa only [conditionedObservationLaw_eq_normalized] using hLaws
  have hNull' : ∀ᵐ x ∂ν,∀ i,((G x).finiteMeasure:Measure OrientedBarycenterPoint) (frontier (D i))=0 := by
    apply ae_all_iff.mpr
    intro i
    exact ae_fixedBarycenterObservation_null hBb m isClosed_frontier.measurableSet (hNull i)
  exact FiniteBorelObservation.tendstoUniformly_countLaw_of_weak ν μ hG
    (fun n ↦ measurable_periodicBarycenterObservation (s n) (z n) hB) hQ hLaw D
    (.of_eval fun i ↦ (measurable_barycenterPoissonCount (hD i)).comp (measurable_const.prodMk measurable_id))
    (fun n ↦ .of_eval fun i ↦ measurable_periodicBarycenterCount (s n) (z n) hB (hD i))
    (fun x i ↦ measureReal_barycenterPoissonObservation_eq_count (hD i) (m,x))
    (fun n A i ↦ measureReal_periodicBarycenterObservation_eq_count (s n) (z n) B (hD i) A)
    hNull'

end NHBandPoisson
