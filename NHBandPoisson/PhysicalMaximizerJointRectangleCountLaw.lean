module

public import NHBandPoisson.PhysicalMaximizerRectangleAgreement
public import NHBandPoisson.BarycenterConditionedBorelRectangleCountVariation
public import NHBandPoisson.DiagonalCountVariation
public import NHBandPoisson.NormalizedRareEvents

/-! The counts from both location readouts converge jointly in total
variation. The two limiting count vectors coincide exactly. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

universe u

def BulkPeriodicMaximizerJointRectangleCountVariation : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,
        ∀ (I : Type u) [Fintype I],∀ (b : I→Bool) (S : I→Set ℂ) (T : I→Set ℝ),
          (∀ i,MeasurableSet (S i)) → (∀ i,Bornology.IsBounded (S i)) →
          (∀ i,MeasurableSet (T i)) → (∀ i,uniformBlockLocationLaw (frontier (T i))=0) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let D i := barycenterRectangle (b i) (S i) (T i)
          let Q := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ))).map
            (fun p i ↦ barycenterPoissonCount (D i) p)
          TendstoUniformly (fun n A ↦ ((matrixLaw (W n) (L n)).map
            (fun M ↦ ((fun i ↦ periodicMaximizerCount (s n) (z n) B (D i) M),
              (fun i ↦ periodicBarycenterCount (s n) (z n) B (D i) M)))).real A)
            (fun A ↦ (Q.map (fun k ↦ (k,k))).real A) atTop

theorem bulkPeriodicMaximizerJointRectangleCountVariation_of_agreement
    (hA : BulkPeriodicMaximizerBarycenterRectangleAgreement.{u})
    (hBary : BulkPeriodicBarycenterBorelRectangleCountVariation.{u}) :
    BulkPeriodicMaximizerJointRectangleCountVariation.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb I _ b S T hS hSb hT hT₀ s D Q
  have hD (i : I) : MeasurableSet (D i) := measurableSet_barycenterRectangle (b i) (hS i) (hT i)
  exact tendstoUniformly_diagonalCopies_of_countAgreement (fun n ↦ matrixLaw (W n) (L n))
    (fun n ↦ Measurable.of_eval fun i ↦ measurable_periodicMaximizerCount (s n) (z n) hB (hD i))
    (fun n ↦ Measurable.of_eval fun i ↦ measurable_periodicBarycenterCount (s n) (z n) hB (hD i)) Q
    (hA δ hδ hδ' W L hW hL hN hScale z hz B hB hBb I b S T hT₀)
    (hBary δ hδ hδ' W L hW hL hN hScale z hz B hB hBb I b S T hS hSb hT hT₀)

def BulkPeriodicMaximizerJointConditionedRectangleCountVariation : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,0<volume.real B → ∀ m : ℕ,
        ∀ (I : Type u) [Fintype I],∀ (b : I→Bool) (S : I→Set ℂ) (T : I→Set ℝ),
          (∀ i,MeasurableSet (S i)) → (∀ i,Bornology.IsBounded (S i)) →
          (∀ i,MeasurableSet (T i)) → (∀ i,uniformBlockLocationLaw (frontier (T i))=0) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let μ n := matrixLaw (W n) (L n)
          let E n := {A : BandMatrix (W n) (L n) | scaledBandWindowCount (s n) (z n) B A=m}
          let ρ n := normalizeMeasureOr (μ n) ((μ n).restrict (E n))
          let ν := Measure.infinitePi (fun _ : ℕ ↦ (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ)))
          let D i := barycenterRectangle (b i) (S i) (T i)
          let Q := ν.map (fun x i ↦ barycenterPoissonCount (D i) (m,x))
          TendstoUniformly (fun n A ↦ ((ρ n).map
            (fun M ↦ ((fun i ↦ periodicMaximizerCount (s n) (z n) B (D i) M),
              (fun i ↦ periodicBarycenterCount (s n) (z n) B (D i) M)))).real A)
            (fun A ↦ (Q.map (fun k ↦ (k,k))).real A) atTop

theorem bulkPeriodicMaximizerJointConditionedRectangleCountVariation_of_agreement
    (hA : BulkPeriodicMaximizerBarycenterRectangleAgreement.{u})
    (hBary : BulkPeriodicBarycenterConditionedBorelRectangleCountVariation.{u})
    (hDen : BulkPoissonBorelWindowCountVariationLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicMaximizerJointConditionedRectangleCountVariation.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m I _ b S T hS hSb hT hT₀ s μ E ρ ν D Q
  let p := (poissonMeasure (volume B).toNNReal).real {m}
  have hp : 0<p := poissonMeasure_real_singleton_pos m hArea
  let F n (A : BandMatrix (W n) (L n)) (i : I) := periodicMaximizerCount (s n) (z n) B (D i) A
  let G n (A : BandMatrix (W n) (L n)) (i : I) := periodicBarycenterCount (s n) (z n) B (D i) A
  have hD (i : I) : MeasurableSet (D i) := measurableSet_barycenterRectangle (b i) (hS i) (hT i)
  have hF n : Measurable (F n) :=
    Measurable.of_eval fun i ↦ measurable_periodicMaximizerCount (s n) (z n) hB (hD i)
  have hG n : Measurable (G n) :=
    Measurable.of_eval fun i ↦ measurable_periodicBarycenterCount (s n) (z n) hB (hD i)
  have hE n : MeasurableSet (E n) :=
    measurableSet_eq_fun (measurable_scaledBandWindowCount (s n) (z n) hB) measurable_const
  have hE' : Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 p) := by
    have hV := tendstoUniformly_scaledBandWindowCount_of_borel_variation matrixLaw bulkMeanDensityLimit
      hDen hδ hδ' W L hW hL hN hScale z hz hB hBb
    apply (hV.tendsto_at ({m}:Set ℕ)).congr
    intro n
    change ((μ n).map (scaledBandWindowCount (s n) (z n) B)).real {m}=(μ n).real (E n)
    rw [measureReal_def,Measure.map_apply (measurable_scaledBandWindowCount _ _ hB) (measurableSet_singleton m)]
    rfl
  have hRare : Tendsto (fun n ↦ (ρ n).real {A | F n A≠G n A}) atTop (𝓝 0) :=
    tendsto_measureReal_normalizedRestrict_of_rare μ E (fun n ↦ {A | F n A≠G n A}) hE hp hE'
      (hA δ hδ hδ' W L hW hL hN hScale z hz B hB hBb I b S T hT₀)
  exact tendstoUniformly_diagonalCopies_of_countAgreement ρ hF hG Q hRare
    (hBary δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m I b S T hS hSb hT hT₀)

end NHBandPoisson
