module

public import NHBandPoisson.PhysicalMaximizerWeakLaw
public import NHBandPoisson.FiniteObservationFixedCountLaw

/-! The maximizing-block weak law also holds given a fixed spectral
total in a positive-area observation window. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical

namespace NHBandPoisson

open FiniteBorelObservation

theorem measureReal_periodicMaximizerObservation_univ {W L : ℕ}
    (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L) :
    ((periodicMaximizerObservation s z B A).finiteMeasure:Measure OrientedBarycenterPoint).real univ=
      2*(scaledBandWindowCount s z B A:ℝ) := by
  unfold periodicMaximizerObservation ofFilteredAtoms
  rw [ofAtoms_measureReal_eq_atomCount _ _ MeasurableSet.univ]
  simpa [atomCount] using periodicBarycenterActiveCard s z B A

theorem measureReal_barycenterPoissonObservation_univ (p : PoissonIIDSample (ℂ×ℝ)) :
    ((barycenterPoissonObservation p).finiteMeasure:Measure OrientedBarycenterPoint).real univ=2*(p.1:ℝ) := by
  unfold barycenterPoissonObservation
  rw [ofAtoms_measureReal_eq_atomCount _ _ MeasurableSet.univ]
  simp [atomCount,Fintype.card_prod]

theorem boundedWindowBarycenterPoissonSampleLaw_real_count {B : Set ℂ}
    (hBb : Bornology.IsBounded B) (m : ℕ) :
    (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ))).real {p | p.1=m}=
      (poissonMeasure (volume B).toNNReal).real {m} := by
  change (poissonIIDLaw (FinitePlanarPoisson.rate ((volume : Measure ℂ).restrict B))
    (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))).real {p | p.1=m}=_
  rw [poissonIIDLaw_real_fst_atom,FinitePlanarPoisson.rate,Measure.restrict_apply_univ]

theorem conditionedPoissonBarycenterObservationLaw_eq_fixedCount {B : Set ℂ}
    (hBb : Bornology.IsBounded B) (hArea : 0<volume.real B) (m : ℕ) :
    conditionedObservationLaw (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
      continuous_barycenterPoissonObservation.measurable {p | p.1=m}=
      boundedWindowBarycenterFixedCountLaw B hBb m := by
  let Q := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
  let ν := (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))
  let ρ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let r := FinitePlanarPoisson.rate ((volume : Measure ℂ).restrict B)
  let E : Set (PoissonIIDSample (ℂ×ℝ)) := {p | p.1=m}
  let G := barycenterPoissonObservation
  have hG : Measurable G := continuous_barycenterPoissonObservation.measurable
  have hr : r=(volume B).toNNReal := by rw [show r=FinitePlanarPoisson.rate ((volume : Measure ℂ).restrict B) from rfl,
    FinitePlanarPoisson.rate,Measure.restrict_apply_univ]
  have hr₀ : 0<r := hr.symm ▸ (show 0<(volume B).toNNReal from hArea)
  have hPos : 0<Q.real E :=
    (boundedWindowBarycenterPoissonSampleLaw_real_count hBb m).symm ▸ (poissonMeasure_real_singleton_pos m hArea)
  have hE : Q E≠0 := fun hz ↦ hPos.ne' (by simp [measureReal_def,hz])
  have hPQ : cond Q E=ρ.map (Prod.mk m) := by
    change cond (poissonIIDLaw r ν) {p | p.1=m}=_
    rw [cond_poissonIIDLaw_fst_atom r ν m hr₀,Measure.dirac_prod]
  apply ProbabilityMeasure.toMeasure_injective
  change (conditionedObservationLaw Q hG E:Measure BarycenterObservation)=ρ.map (fun x ↦ G (m,x))
  rw [conditionedObservationLaw_toMeasure_of_ne_zero Q hG hE,hPQ]
  have hMk : Measurable (Prod.mk m : (ℕ→ℂ×ℝ)→PoissonIIDSample (ℂ×ℝ)) :=
    measurable_const.prodMk measurable_id
  exact Measure.map_map hG hMk

def BulkPeriodicMaximizerConditionedWeakLawLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,∀ hB : MeasurableSet B,∀ hBb : Bornology.IsBounded B,0<volume.real B → ∀ m : ℕ,
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        let E n := {A : BandMatrix (W n) (L n) | scaledBandWindowCount (s n) (z n) B A=m}
        Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
          (measurable_periodicMaximizerObservation (s n) (z n) hB) (E n)) atTop
          (𝓝 (boundedWindowBarycenterFixedCountLaw B hBb m))

theorem bulkPeriodicMaximizerConditionedWeakLawLimit_of_weak
    (h : BulkPeriodicMaximizerWeakLawLimit) : BulkPeriodicMaximizerConditionedWeakLawLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m s E
  let Q := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
  let F := barycenterPoissonObservation
  let μ n := matrixLaw (W n) (L n)
  let Y n := periodicMaximizerObservation (W:=W n) (L:=L n) (s n) (z n) B
  let C n := scaledBandWindowCount (W:=W n) (L:=L n) (s n) (z n) B
  have hF : Measurable F := continuous_barycenterPoissonObservation.measurable
  have hY n : Measurable (Y n) := measurable_periodicMaximizerObservation (s n) (z n) hB
  have hWeak : Tendsto (fun n ↦ observationLaw (μ n) (hY n)) atTop (𝓝 (observationLaw Q hF)) :=
    h δ hδ hδ' W L hW hL hN hScale z hz B hB hBb
  have hC n : Measurable (C n) := measurable_scaledBandWindowCount (s n) (z n) hB
  have hFix : conditionedObservationLaw Q hF {p | p.1=m}=boundedWindowBarycenterFixedCountLaw B hBb m :=
    conditionedPoissonBarycenterObservationLaw_eq_fixedCount hBb hArea m
  have hReg : (conditionedObservationLaw Q hF {p | p.1=m}:Measure BarycenterObservation).InnerRegularWRT
      IsCompact IsOpen := hFix.symm ▸ boundedWindowBarycenterFixedCountLaw_innerRegular B hBb m
  have hPos : 0<Q.real {p | p.1=m} :=
    (boundedWindowBarycenterPoissonSampleLaw_real_count hBb m).symm ▸ (poissonMeasure_real_singleton_pos m hArea)
  have hLim := tendsto_conditionedObservationLaw_of_weak_and_mass Q μ hF hY hWeak
    measurable_fst hC (by norm_num : (0:ℝ)<2) measureReal_barycenterPoissonObservation_univ
    (fun n A ↦ measureReal_periodicMaximizerObservation_univ (s n) (z n) B A) m hPos hReg
  exact (congrArg nhds hFix) ▸ hLim

end NHBandPoisson
