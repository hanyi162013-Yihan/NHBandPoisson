module

public import NHBandPoisson.PhysicalLeafWindowCountIndicator
public import NHBandPoisson.ProportionalPoissonConditionedPositions

/-! The joint physically marked window law also converges conditional
on any prescribed periodic eigenvalue count in a positive-area window. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

open FinitePlanarPoisson

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem physicalLeafPeriodicTotalEvent_preimage_appendLeafCopies_restrictSpectralViews
    {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    (appendLeafCopies ∘ restrictSpectralViews B) ⁻¹'
        physicalLeafPeriodicTotalEvent (I:=I) B m=periodicConfigurationTotalEvent (I:=I) B m := by
  ext x
  change ⌊(((x (some none)).measure.restrict B) B).toReal⌋₊=m ↔
    ⌊((x (some none)).measure B).toReal⌋₊=m
  rw [Measure.restrict_apply hB,inter_self]

theorem ae_poissonPhysicalLeafWindow_periodicState
    (p : I→Ioi (0:ℝ)) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {H : (PhysicalLeafView I→PlanarVagueMeasure)→Prop} (hH : MeasurableSet {q | H q})
    (hProp : ∀ (q : PhysicalLeafView I→PlanarVagueMeasure) (x : State),
      q (.inl (some none))=configuration x →
      (∀ j∈Finset.range x.1,x.2 j∈B) → H q) :
    ∀ᵐ q ∂((((proportionalRingOpenPartitionPoissonLaw p).map (restrictSpectralViews B)).map
      appendLeafCopies):Measure (PhysicalLeafView I→PlanarVagueMeasure)), H q := by
  let ν := Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)
  let G := proportionalPartitionPoissonSample p
  let Y := appendLeafCopies ∘ restrictSpectralViews B ∘ G
  have hA := (continuous_appendLeafCopies (I:=I) (X:=PlanarVagueMeasure)).measurable
  have hR := measurable_restrictSpectralViews (C:=Option (Option I)) hB
  have hG := measurable_proportionalPartitionPoissonSample p
  have hY : Measurable Y := hA.comp (hR.comp hG)
  have hEq : ν.map Y=((((proportionalRingOpenPartitionPoissonLaw p).map
    (restrictSpectralViews B)).map appendLeafCopies):Measure (PhysicalLeafView I→PlanarVagueMeasure)) := by
    rw [← Measure.map_map hA (hR.comp hG),← Measure.map_map hR hG,map_proportionalPartitionPoissonSample]
    rfl
  rw [← hEq]
  apply (ae_map_iff hY.aemeasurable hH).mpr
  obtain ⟨R,_,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have hBk : B⊆ball (0:ℂ) (k:ℝ) := hBR.trans (ball_subset_ball hk.le)
  apply ae_of_all
  intro v
  let x := restrictState B (proportionalPartitionPoissonWindowStates p k v (some none))
  apply hProp (Y v) x
  · apply PlanarVagueMeasure.ext_measure
    change ((G v (some none)).measure.restrict B)=(configuration x).measure
    rw [measure_configuration_restrictState hB,measure_configuration_proportionalPartitionPoissonWindowStates,
      Measure.restrict_restrict hB,inter_eq_left.mpr hBk]
  · intro j hj
    exact windowState_activeMarks_mem hB _ j hj

theorem poissonPhysicalLeafWindow_conditional_eq
    (p : I→Ioi (0:ℝ)) {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ)
    (hPos : 0<(proportionalRingOpenPartitionPoissonLaw p : Measure (Option (Option I)→PlanarVagueMeasure)).real
      (periodicConfigurationTotalEvent B m)) :
    conditionedObservationLaw
      ((((proportionalRingOpenPartitionPoissonLaw p).map (restrictSpectralViews B)).map appendLeafCopies):
        Measure (PhysicalLeafView I→PlanarVagueMeasure)) measurable_id (physicalLeafPeriodicTotalEvent B m)=
      (conditionedPartitionWindowLaw (proportionalRingOpenPartitionPoissonLaw p) hB m).map appendLeafCopies := by
  let Q₀ := proportionalRingOpenPartitionPoissonLaw p
  let R := restrictSpectralViews (C:=Option (Option I)) B
  let Q := (Q₀.map R).map appendLeafCopies
  let D := periodicConfigurationTotalEvent (I:=I) B m
  let E := physicalLeafPeriodicTotalEvent (I:=I) B m
  let F := appendLeafCopies (I:=I) (X:=PlanarVagueMeasure)
  have hF : Measurable F := continuous_appendLeafCopies.measurable
  have hR : Measurable R := measurable_restrictSpectralViews hB
  have hFE : (F∘R) ⁻¹' E=D := physicalLeafPeriodicTotalEvent_preimage_appendLeafCopies_restrictSpectralViews hB m
  have hT : MeasurePreserving (F∘R) (Q₀:Measure _) (Q:Measure _) := by
    refine ⟨hF.comp hR,?_⟩
    change (Q₀:Measure _).map (F∘R)=(((Q₀:Measure _).map R).map F)
    exact (Measure.map_map hF hR).symm
  have hE := measurableSet_physicalLeafPeriodicTotalEvent (I:=I) hB m
  have hCond := conditionedObservationLaw_comp_of_measurePreserving hT measurable_id hE
  rw [hFE] at hCond
  change conditionedObservationLaw (Q:Measure _) measurable_id E=_
  rw [← hCond]
  have hD : (Q₀:Measure _) D≠0 := fun hz ↦ hPos.ne' (by change (Q₀:Measure _).real D=0; rw [measureReal_def,hz,ENNReal.toReal_zero])
  apply ProbabilityMeasure.toMeasure_injective
  have hLeft := conditionedObservationLaw_toMeasure_of_ne_zero (Q₀:Measure _) (measurable_id.comp hT.measurable) hD
  have hRight := conditionedObservationLaw_toMeasure_of_ne_zero (Q₀:Measure _) hR hD
  change (conditionedObservationLaw (Q₀:Measure _) (measurable_id.comp hT.measurable) D:Measure _)=
    ((conditionedObservationLaw (Q₀:Measure _) hR D:Measure _).map F)
  rw [hLeft,hRight,Measure.map_map hF hR]
  rfl

universe u

def BulkPeriodicPhysicalLeafConditionedWindowLawLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I≃(P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ p : I→Ioi (0:ℝ),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ B : Set ℂ,∀ hB : MeasurableSet B,Bornology.IsBounded B → 0<volume.real B →
            ∀ a : ℂ,a∉B → ∀ m : ℕ,
              let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
              let ε n := poissonLocalizationTolerance (W n) (W n*L n)
              Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
                (measurable_physicalLeafWindowObservation (P n) (e n) (s n) (z n) a hB (ε n))
                {A | scaledBandWindowCount (s n) (z n) B A=m}) atTop
                (𝓝 ((conditionedPartitionWindowLaw (proportionalRingOpenPartitionPoissonLaw p) hB m).map appendLeafCopies))

set_option maxHeartbeats 1700000 in
theorem bulkPeriodicPhysicalLeafConditionedWindowLawLimit_of_windowLaw
    (hLaw : BulkPeriodicPhysicalLeafWindowLawLimit.{u}) :
    BulkPeriodicPhysicalLeafConditionedWindowLawLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz B hB hBb hArea a ha m s ε
  let μ n := matrixLaw (W n) (L n)
  let F n := physicalLeafWindowObservation (W:=W n) (P n) (e n) (s n) (z n) a B (ε n)
  have hF n : Measurable (F n) := measurable_physicalLeafWindowObservation (P n) (e n) (s n) (z n) a hB (ε n)
  let X := PhysicalLeafView I→PlanarVagueMeasure
  let Xₙ n : ProbabilityMeasure X := observationLaw (μ n) (hF n)
  let D := physicalLeafPeriodicTotalEvent (I:=I) B m
  let Q₀ := proportionalRingOpenPartitionPoissonLaw p
  let Z := appendLeafCopies ∘ restrictSpectralViews (C:=Option (Option I)) B
  let Q := (Q₀.map (restrictSpectralViews B)).map appendLeafCopies
  have hZ : Measurable Z := continuous_appendLeafCopies.measurable.comp (measurable_restrictSpectralViews hB)
  have hQ : MeasurePreserving Z (Q₀:Measure _) (Q:Measure _) := by
    refine ⟨hZ,?_⟩
    change (Q₀:Measure _).map Z=(((Q₀:Measure _).map (restrictSpectralViews B)).map appendLeafCopies)
    exact (Measure.map_map continuous_appendLeafCopies.measurable (measurable_restrictSpectralViews hB)).symm
  have hD : MeasurableSet D := measurableSet_physicalLeafPeriodicTotalEvent hB m
  have hPos₀ : 0<(Q₀:Measure (Option (Option I)→PlanarVagueMeasure)).real (periodicConfigurationTotalEvent B m) := by
    have hSum := OpenPathPartition.sum_labeledLeafProportions L P e
      (fun n ↦ (by decide : 0<4).trans_le (hL n)) p hp
    rw [proportionalRingOpenPartitionPoissonLaw_real_periodicConfigurationTotalEvent p hSum hB hBb]
    exact poissonMeasure_real_singleton_pos m (by exact hArea)
  have hPos : 0<(Q:Measure _).real D := by
    rw [measureReal_def,← hQ.map_eq,Measure.map_apply hZ hD,← measureReal_def,
      physicalLeafPeriodicTotalEvent_preimage_appendLeafCopies_restrictSpectralViews hB m]
    exact hPos₀
  have hUncond := hLaw δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz B hB hBb a ha
  obtain ⟨w,hw⟩ := exists_physicalLeafPeriodicCountIndicator (I:=I) hB hBb m
  let H := {q : X | w q=D.indicator (1:X→ℝ) q}
  have hH : MeasurableSet H := measurableSet_eq_fun w.continuous.measurable (measurable_const.indicator hD)
  have hQw : ∀ᵐ q ∂(Q:Measure X),w q=D.indicator (1:X→ℝ) q :=
    ae_poissonPhysicalLeafWindow_periodicState p hB hBb hH hw
  have hXw (n : ℕ) : ∀ᵐ q ∂(Xₙ n:Measure X),w q=D.indicator (1:X→ℝ) q := by
    change ∀ᵐ q ∂(μ n).map (F n),w q=D.indicator (1:X→ℝ) q
    apply (ae_map_iff (hF n).aemeasurable hH).mpr
    apply ae_of_all
    intro A
    let J := ringOpenLeafWindowStates (P n) (e n) (s n) (z n) B A (some none)
    exact hw (F n A) J rfl (fun j hj ↦ windowState_activeMarks_mem hB _ j hj)
  have hCond := tendsto_conditionedIdentityLaw_of_common_continuous_indicator Xₙ Q hUncond hD w hXw hQw hPos
  rw [poissonPhysicalLeafWindow_conditional_eq p hB m hPos₀] at hCond
  apply hCond.congr'
  apply Eventually.of_forall
  intro n
  have hFn : MeasurePreserving (F n) (μ n) (Xₙ n:Measure X) := ⟨hF n,rfl⟩
  have hPre : F n ⁻¹' D={A | scaledBandWindowCount (s n) (z n) B A=m} := by
    ext A
    let J := ringOpenLeafWindowStates (P n) (e n) (s n) (z n) B A (some none)
    change planarVagueWindowCount B (configuration J)=m ↔ scaledBandWindowCount (s n) (z n) B A=m
    rw [windowCount_configuration_eq_state_count hB J (fun j hj ↦ windowState_activeMarks_mem hB _ j hj)]
    change (windowState B (ringOpenPartitionViewEigenvalues (P n) (e n) (s n) (z n) A (some none))).1=m ↔ _
    rw [windowState_count]
    rfl
  have he := conditionedObservationLaw_comp_of_measurePreserving hFn measurable_id hD
  rw [hPre] at he
  exact he.symm

theorem conditionedPhysicalLeafPoissonLaw_eq_allocationPositions
    (p : I→Ioi (0:ℝ)) (hp : (∑ i,(p i:ℝ))=1) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hArea : 0<volume.real B) (m : ℕ) :
    ((conditionedPartitionWindowLaw (proportionalRingOpenPartitionPoissonLaw p) hB m).map appendLeafCopies:
      Measure (PhysicalLeafView I→PlanarVagueMeasure))=
      ((cond (poissonCountVectorLaw (fun i ↦ (p i:ℝ).toNNReal*(volume B).toNNReal))
        (poissonAllocationTotalEvent I m)).prod (iidPoissonPositionFamily I (volume.restrict B))).map
        (appendLeafCopies ∘ poissonAllocationConfiguration) := by
  change ((conditionedPartitionWindowLaw (proportionalRingOpenPartitionPoissonLaw p) hB m:
    Measure (Option (Option I)→PlanarVagueMeasure))).map appendLeafCopies=_
  rw [conditionedPartitionWindowLaw_proportionalPoisson_eq_allocationPositions p hp hB hBb hArea m,
    Measure.map_map continuous_appendLeafCopies.measurable measurable_poissonAllocationConfiguration]

end NHBandPoisson
