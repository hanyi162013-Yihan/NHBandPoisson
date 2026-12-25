module

public import NHBandPoisson.PlanarVagueBorelWindowMass
public import NHBandPoisson.CutPathWindowPoissonQuarterRootRate
public import NHBandPoisson.BorelWindowCountCoupling

/-! A single Poisson configuration in a bounded observation region
determines the joint count law of any Borel windows inside it. -/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace NHBandPoisson

namespace PlanarVagueMeasure

noncomputable def borelWindowCountVector {I : Type*} (B : I→Set ℂ) (p : PlanarVagueMeasure) : I→ℕ :=
  fun i ↦ ⌊p.measure.real (B i)⌋₊

theorem measurable_borelWindowCountVector {I : Type*} {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) :
    Measurable (borelWindowCountVector B) :=
  Measurable.of_eval fun i ↦ (measurable_borelWindowMass (hB i) (hBb i)).nat_floor

end PlanarVagueMeasure

namespace PlanarPoissonSample

theorem map_windowLaw_borelWindowCountVector {I : Type*} [Fintype I] {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) {U : Set ℂ} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hSub : ∀ i,B i⊆U) :
    (FinitePlanarPoisson.windowLaw U hUb:Measure PlanarVagueMeasure).map
      (PlanarVagueMeasure.borelWindowCountVector B)=borelWindowCountVectorLaw B := by
  rw [← map_law_restrictedConfiguration hU hUb,Measure.map_map
    (PlanarVagueMeasure.measurable_borelWindowCountVector hB (fun i ↦ hUb.subset (hSub i)))
    (measurable_restrictedConfiguration hU hUb)]
  unfold borelWindowCountVectorLaw
  congr 1
  funext x i
  unfold PlanarVagueMeasure.borelWindowCountVector
  change ⌊((atoms x).restrict U (B i)).toReal⌋₊=⌊(atoms x (B i)).toReal⌋₊
  rw [Measure.restrict_apply (hB i),inter_eq_left.mpr (hSub i)]

end PlanarPoissonSample

namespace OpenPathPartition

theorem map_windowConfiguration_borelWindowCountVector {W L : ℕ} (P : OpenPathPartition L)
    (s : ℝ) (z : ℂ) {I : Type*} {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) (hSub : ∀ i,B i⊆U) :
    ((matrixLaw W L).map (P.unfoldedRingLeafWindowConfiguration s z U)).map
      (PlanarVagueMeasure.borelWindowCountVector B)=
      (matrixLaw W L).map (fun A i ↦ finitePointWindowCount (P.unfoldedRingLeafEigenvalues s z A) (B i)) := by
  rw [Measure.map_map
    (PlanarVagueMeasure.measurable_borelWindowCountVector hB (fun i ↦ hUb.subset (hSub i)))
    (P.measurable_unfoldedRingLeafWindowConfiguration W s z hU)]
  congr 1
  funext A i
  change ⌊((P.unfoldedRingLeafWindowConfiguration s z U A).measure (B i)).toReal⌋₊=_
  rw [P.measure_unfoldedRingLeafWindowConfiguration_eq_restrict s z hU,
    Measure.restrict_apply (hB i),inter_eq_left.mpr (hSub i),measure_ofFinite_eq_windowCount _ (hB i),
    ENNReal.toReal_natCast,Nat.floor_natCast]

theorem abs_cutPathBorelWindowCountVectorLaw_sub_poisson_le_of_windowConfiguration {W L : ℕ}
    (P : OpenPathPartition L) (s : ℝ) (z : ℂ) {I : Type*} [Fintype I]
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) {U : Set ℂ} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hSub : ∀ i,B i⊆U) {ε : ℝ}
    (hVar : ∀ T : Set PlanarVagueMeasure,MeasurableSet T →
      |((matrixLaw W L).map (P.unfoldedRingLeafWindowConfiguration s z U)).real T-
        (FinitePlanarPoisson.windowLaw U hUb:Measure PlanarVagueMeasure).real T|≤ε)
    (S : Set (I→ℕ)) :
    |((matrixLaw W L).map (fun A i ↦ finitePointWindowCount (P.unfoldedRingLeafEigenvalues s z A) (B i))).real S-
      (PlanarPoissonSample.borelWindowCountVectorLaw B).real S|≤ε := by
  rw [← P.map_windowConfiguration_borelWindowCountVector s z hB hU hUb hSub,
    ← PlanarPoissonSample.map_windowLaw_borelWindowCountVector hB hU hUb hSub]
  have hCount := PlanarVagueMeasure.measurable_borelWindowCountVector hB (fun i ↦ hUb.subset (hSub i))
  have hS := S.to_countable.measurableSet
  simp only [measureReal_def,Measure.map_apply hCount hS]
  exact hVar _ (hCount hS)

end OpenPathPartition

end NHBandPoisson
