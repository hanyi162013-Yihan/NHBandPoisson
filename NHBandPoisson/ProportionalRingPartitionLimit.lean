module

public import NHBandPoisson.JointProportionalPartitionLimit

/-! The exact joint law of a periodic matrix and the spectra of its
actual macroscopic cut pieces converges to a superposition and its
independent components. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped Topology

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I] {W L : ℕ}

theorem measurable_ringLabeledLeafConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) :
    Measurable (P.labeledLeafConfiguration (W:=W) e s z ∘ cutPeriodicWrap) := by
  apply Measurable.of_eval
  intro i
  have hA : Measurable (fun A : BandMatrix W L ↦ P.leafMatrix (cutPeriodicWrap A) (e i)) :=
    (measurable_pi_apply (e i)).comp (P.measurePreserving_ringLeafMatrix W).measurable
  exact continuous_ofFinite.measurable.comp ((measurable_unfoldedRingEigenvalues s z).comp hA)

def ringPartitionJointLaw (P : OpenPathPartition L) (e : I ≃ P.Leaf) (s : ℝ) (z : ℂ) :
    ProbabilityMeasure (Option I → PlanarVagueMeasure) :=
  observationLaw (matrixLaw W L) (measurable_withParentSpectrum
    (continuous_ofFinite.measurable.comp (measurable_unfoldedRingEigenvalues s z))
    (measurable_ringLabeledLeafConfiguration P e s z))

universe u

def BulkProportionalRingPartitionLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          Tendsto (fun n ↦ ringPartitionJointLaw (W:=W n) (P n) (e n)
            (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n)) atTop
            (𝓝 ((independentProportionalPlanarPoissonLaw p).map withSuperposedSpectrum))

theorem bulkProportionalRingPartitionLimit_of_open_and_densityLower
    (hOpen : OpenChainPoissonLimit bulkMeanDensityLimit)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkProportionalRingPartitionLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hP z hz
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let μ n := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := ofFinite
    (fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n))
  let Y (n : ℕ) := (P n).labeledLeafConfiguration (W:=W n) (e n) (s n) (z n) ∘ cutPeriodicWrap
  have hX n : Measurable (X n) :=
    continuous_ofFinite.measurable.comp (measurable_unfoldedRingEigenvalues (s n) (z n))
  have hY n : Measurable (Y n) := measurable_ringLabeledLeafConfiguration (P n) (e n) (s n) (z n)
  have hLaw n : observationLaw (μ n) (hY n)=independentOpenLeafSpectraLaw (W n)
      (fun i ↦ (P n).leafLength (e n i)) (s n) (z n) :=
    ProbabilityMeasure.toMeasure_injective ((P n).map_ringLabeledLeafConfiguration (e n) (s n) (z n))
  have hPoss := OpenPathPartition.tendsto_labeledLeafSpectraLaws hOpen hδ hδ' W L P e hW hL hLeaf
    hN hScale p hP z hz
  have hLeaves : Tendsto (fun n ↦ observationLaw (μ n) (hY n)) atTop
      (𝓝 (independentProportionalPlanarPoissonLaw p)) := by
    simp_rw [hLaw]
    exact hPoss
  exact tendsto_jointParentAndLeafObservationLaw μ X Y hX hY _ (independentProportionalPlanarPoissonLaw_innerRegular p)
    hLeaves (fun f ↦ tendsto_integral_abs_ringPartitionLaplaceDifference hLower hδ hδ' W L P e
      hW hL hN hScale p hP z hz f)

end NHBandPoisson
