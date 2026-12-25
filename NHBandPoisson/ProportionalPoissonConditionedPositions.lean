module

public import NHBandPoisson.FinitePoissonAllocationSeed
public import NHBandPoisson.ProportionalPartitionConditionedWindowLaw

/-! In the limiting Borel window law conditioned on a periodic
count, the counts have their multinomial allocation and the
locations remain independent normalized area samples. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem cond_prod_preimage_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsProbabilityMeasure ν] (E : Set X) :
    cond (μ.prod ν) (Prod.fst ⁻¹' E)=(cond μ E).prod ν := by
  have he : (Prod.fst ⁻¹' E : Set (X×Y))=E×ˢuniv := by
    ext x
    simp
  rw [he]
  unfold ProbabilityTheory.cond
  rw [Measure.prod_prod,measure_univ,mul_one,← Measure.prod_restrict,Measure.restrict_univ,Measure.prod_smul_left]

variable {I : Type*} [Fintype I]

def poissonAllocationTotalEvent (I : Type*) [Fintype I] (m : ℕ) : Set (I→ℕ) :=
  {k | ∑ i,k i=m}

theorem measurableSet_poissonAllocationTotalEvent (m : ℕ) :
    MeasurableSet (poissonAllocationTotalEvent I m) :=
  MeasurableSet.of_discrete

omit [Fintype I] in
theorem periodicConfigurationTotalEvent_eq_preimage_restrict
    (U : Set ℂ) (m : ℕ) :
    periodicConfigurationTotalEvent (I:=I) U m=
      restrictSpectralViews U ⁻¹' periodicConfigurationTotalEvent (I:=I) univ m := by
  ext q
  change (⌊((q (some none)).measure U).toReal⌋₊=m) ↔
    (⌊(((q (some none)).measure.restrict U) univ).toReal⌋₊=m)
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem poissonAllocationConfiguration_preimage_periodicTotal (m : ℕ) :
    poissonAllocationConfiguration (I:=I) ⁻¹' periodicConfigurationTotalEvent univ m =
      Prod.fst ⁻¹' poissonAllocationTotalEvent I m := by
  ext x
  change (planarVagueWindowCount univ (poissonAllocationConfiguration x (some none))=m) ↔ (∑ i,x.1 i=m)
  rw [planarVagueWindowCount_univ_poissonAllocationConfiguration]

set_option maxHeartbeats 1800000 in
theorem conditionedPartitionWindowLaw_proportionalPoisson_eq_allocationPositions
    (p : I → Ioi (0:ℝ)) (hp : (∑ i,(p i:ℝ))=1) {U : Set ℂ}
    (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) (ha : 0<volume.real U) (m : ℕ) :
    (conditionedPartitionWindowLaw (proportionalRingOpenPartitionPoissonLaw p) hU m :
      Measure (Option (Option I) → PlanarVagueMeasure)) =
      ((cond (poissonCountVectorLaw (fun i ↦ (p i:ℝ).toNNReal*(volume U).toNNReal))
        (poissonAllocationTotalEvent I m)).prod (iidPoissonPositionFamily I (volume.restrict U))).map
        poissonAllocationConfiguration := by
  let C := Option (Option I)
  let σ := (volume : Measure ℂ).restrict U
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hUb).ne
  let w (i : I) := (p i:ℝ).toNNReal
  have hw (i : I) : 0<w i := Real.toNNReal_pos.mpr (p i).property
  let μ := poissonAllocationSeedLaw w σ
  let G := poissonAllocationConfiguration (I:=I)
  let Q := proportionalRingOpenPartitionPoissonLaw p
  let V := restrictSpectralViews (C:=C) U
  let D := Q.map V
  have hV : Measurable V := measurable_restrictSpectralViews hU
  have hR : MeasurePreserving V (Q : Measure (C → PlanarVagueMeasure)) (D : Measure (C → PlanarVagueMeasure)) :=
    ⟨hV,rfl⟩
  have hGen : MeasurePreserving G μ (D : Measure (C → PlanarVagueMeasure)) := by
    refine ⟨measurable_poissonAllocationConfiguration,?_⟩
    rw [show D = _ from map_proportionalRingOpenPartitionPoissonLaw_restrict_eq_finite p hU hUb]
    exact map_poissonAllocationSeedLaw_configuration w hw σ
  let E := periodicConfigurationTotalEvent (I:=I) U m
  let A := periodicConfigurationTotalEvent (I:=I) univ m
  let N := poissonAllocationTotalEvent I m
  have hE : E=V ⁻¹' A := periodicConfigurationTotalEvent_eq_preimage_restrict U m
  have hA : MeasurableSet A := measurableSet_periodicConfigurationTotalEvent MeasurableSet.univ m
  have hAg : G ⁻¹' A=Prod.fst ⁻¹' N := poissonAllocationConfiguration_preimage_periodicTotal m
  have hRate : FinitePlanarPoisson.rate σ=(volume U).toNNReal := by
    change ((volume : Measure ℂ).restrict U univ).toNNReal=_
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hEPos : 0<(Q : Measure (C → PlanarVagueMeasure)).real E := by
    change 0<(proportionalRingOpenPartitionPoissonLaw p : Measure (C → PlanarVagueMeasure)).real
      (periodicConfigurationTotalEvent U m)
    rw [proportionalRingOpenPartitionPoissonLaw_real_periodicConfigurationTotalEvent p hp hU hUb m,
      poissonMeasure_real_singleton]
    have ha' : (0:ℝ)<((volume U).toNNReal:ℝ) := ha
    positivity
  have hE₀ : (Q : Measure (C → PlanarVagueMeasure)) E≠0 :=
    fun h ↦ hEPos.ne' (by simp [measureReal_def,h])
  have hD₀ : (D : Measure (C → PlanarVagueMeasure)) A≠0 := by
    rw [← hR.map_eq,Measure.map_apply hV hA,← hE]
    exact hE₀
  have hMu₀ : μ (G ⁻¹' A)≠0 := by
    rw [← Measure.map_apply hGen.measurable hA,hGen.map_eq]
    exact hD₀
  have hRestrict := conditionedObservationLaw_comp_of_measurePreserving hR measurable_id hA
  change conditionedObservationLaw (Q : Measure (C → PlanarVagueMeasure)) hV (V ⁻¹' A)=_ at hRestrict
  have hGrouped := conditionedObservationLaw_comp_of_measurePreserving hGen measurable_id hA
  change (conditionedObservationLaw (Q : Measure (C → PlanarVagueMeasure)) hV E : Measure (C → PlanarVagueMeasure))=_
  rw [hE,hRestrict,← hGrouped,conditionedObservationLaw_toMeasure_of_ne_zero _ _ hMu₀,hAg]
  change (cond ((poissonCountVectorLaw (fun i ↦ w i*FinitePlanarPoisson.rate σ)).prod
      (iidPoissonPositionFamily I σ)) (Prod.fst ⁻¹' N)).map G=_
  rw [cond_prod_preimage_fst,hRate]

end NHBandPoisson
