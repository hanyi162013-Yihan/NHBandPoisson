module

public import NHBandPoisson.ProportionalRingOpenPartitionLimit

/-! The open parent and its actual independent subpaths have the
same superposition limit under their original joint law. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped Topology

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I] {W L : ℕ}

omit [Fintype I] in
def dropPeriodicParent (q : Option (Option I) → PlanarVagueMeasure) : Option I → PlanarVagueMeasure :=
  fun i ↦ i.elim (q none) (fun j ↦ q (some (some j)))

omit [Fintype I] in
theorem continuous_dropPeriodicParent : Continuous (dropPeriodicParent (I:=I)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_apply none
  | some i => exact continuous_apply (some (some i))

def openPartitionConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) : Option I → PlanarVagueMeasure :=
  withParentSpectrum (ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)))
    (P.labeledLeafConfiguration e s z A)

theorem measurable_openPartitionConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) : Measurable (openPartitionConfiguration (W:=W) P e s z) := by
  apply measurable_withParentSpectrum
    (continuous_ofFinite.measurable.comp (measurable_unfoldedRingEigenvalues s z))
  apply Measurable.of_eval
  intro i
  have hA : Measurable (fun A : BandMatrix W L ↦ P.leafMatrix A (e i)) :=
    (measurable_pi_apply (e i)).comp (P.measurePreserving_leafMatrix W).measurable
  exact continuous_ofFinite.measurable.comp ((measurable_unfoldedRingEigenvalues s z).comp hA)

def openPartitionJointLaw (P : OpenPathPartition L) (e : I ≃ P.Leaf) (s : ℝ) (z : ℂ) :
    ProbabilityMeasure (Option I → PlanarVagueMeasure) :=
  observationLaw (openMatrixLaw W L) (measurable_openPartitionConfiguration P e s z)

theorem ringOpenPartitionJointLaw_dropPeriodicParent
    (P : OpenPathPartition L) (e : I ≃ P.Leaf) (s : ℝ) (z : ℂ) :
    (ringOpenPartitionJointLaw (W:=W) P e s z).map dropPeriodicParent=
      openPartitionJointLaw (W:=W) P e s z := by
  let X (A : BandMatrix W L) := withParentSpectrum (openCutConfiguration s z A)
    (ringPartitionConfiguration P e s z A)
  have hX : Measurable X := measurable_withParentSpectrum (measurable_openCutConfiguration s z)
    (measurable_ringPartitionConfiguration P e s z)
  have hC := measurePreserving_cutPeriodicWrap W L
  apply ProbabilityMeasure.toMeasure_injective
  change ((matrixLaw W L).map X).map dropPeriodicParent=
    (openMatrixLaw W L).map (openPartitionConfiguration (W:=W) P e s z)
  have he : dropPeriodicParent ∘ X=openPartitionConfiguration (W:=W) P e s z ∘ cutPeriodicWrap := by
    funext A i
    cases i <;> rfl
  rw [Measure.map_map continuous_dropPeriodicParent.measurable hX,he,← Measure.map_map
    (measurable_openPartitionConfiguration P e s z) hC.measurable,hC.map_eq]

theorem proportionalRingOpenPartitionPoissonLaw_dropPeriodicParent (p : I → Ioi (0:ℝ)) :
    (proportionalRingOpenPartitionPoissonLaw p).map dropPeriodicParent=
      (independentProportionalPlanarPoissonLaw p).map withSuperposedSpectrum := by
  let G := duplicateParentSpectrum ∘ withSuperposedSpectrum (I:=I)
  have hG : Continuous G := continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum
  have he : dropPeriodicParent ∘ G=withSuperposedSpectrum (I:=I) := by
    funext q i
    cases i <;> rfl
  apply ProbabilityMeasure.toMeasure_injective
  change ((independentProportionalPlanarPoissonLaw p : Measure (I→PlanarVagueMeasure)).map G).map
    dropPeriodicParent=(independentProportionalPlanarPoissonLaw p : Measure (I→PlanarVagueMeasure)).map
      withSuperposedSpectrum
  rw [Measure.map_map continuous_dropPeriodicParent.measurable hG.measurable,he]

universe u

def BulkProportionalOpenPartitionLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          Tendsto (fun n ↦ openPartitionJointLaw (W:=W n) (P n) (e n)
            (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n)) atTop
            (𝓝 ((independentProportionalPlanarPoissonLaw p).map withSuperposedSpectrum))

theorem bulkProportionalOpenPartitionLimit_of_ringOpen
    (hBoth : BulkProportionalRingOpenPartitionLimit.{u}) : BulkProportionalOpenPartitionLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hP z hz
  have h := hBoth δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hP z hz
  simpa only [ringOpenPartitionJointLaw_dropPeriodicParent,proportionalRingOpenPartitionPoissonLaw_dropPeriodicParent]
    using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_dropPeriodicParent

end NHBandPoisson
