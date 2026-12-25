module

public import NHBandPoisson.SingleCutPartitionLaplaceBridge

/-! Couple the periodic spectrum, its open cut, and all macroscopic
cut pieces using the same Gaussian matrix. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped Topology

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I] {W L : ℕ}

def ringPartitionConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) : Option I → PlanarVagueMeasure :=
  withParentSpectrum (ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)))
    (P.labeledLeafConfiguration e s z (cutPeriodicWrap A))

theorem measurable_ringPartitionConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) : Measurable (ringPartitionConfiguration (W:=W) P e s z) :=
  measurable_withParentSpectrum
    (continuous_ofFinite.measurable.comp (measurable_unfoldedRingEigenvalues s z))
    (measurable_ringLabeledLeafConfiguration P e s z)

def openCutConfiguration (s : ℝ) (z : ℂ) (A : BandMatrix W L) : PlanarVagueMeasure :=
  ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues (cutPeriodicWrap A) j-z))

theorem measurable_openCutConfiguration (s : ℝ) (z : ℂ) :
    Measurable (openCutConfiguration (W:=W) (L:=L) s z) :=
  (continuous_ofFinite.measurable.comp (measurable_unfoldedRingEigenvalues s z)).comp
    (measurePreserving_cutPeriodicWrap W L).measurable

def ringOpenPartitionJointLaw (P : OpenPathPartition L) (e : I ≃ P.Leaf) (s : ℝ) (z : ℂ) :
    ProbabilityMeasure (Option (Option I) → PlanarVagueMeasure) :=
  observationLaw (matrixLaw W L) (measurable_withParentSpectrum
    (measurable_openCutConfiguration s z) (measurable_ringPartitionConfiguration P e s z))

omit [Fintype I] in
def duplicateParentSpectrum (q : Option I → PlanarVagueMeasure) : Option (Option I) → PlanarVagueMeasure :=
  withParentSpectrum (q none) q

omit [Fintype I] in
theorem continuous_duplicateParentSpectrum : Continuous (duplicateParentSpectrum (I:=I)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_apply none
  | some i => exact continuous_apply i

def proportionalRingOpenPartitionPoissonLaw (p : I → Ioi (0:ℝ)) :
    ProbabilityMeasure (Option (Option I) → PlanarVagueMeasure) :=
  (independentProportionalPlanarPoissonLaw p).map (duplicateParentSpectrum ∘ withSuperposedSpectrum)

universe u

def BulkProportionalRingOpenPartitionLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          Tendsto (fun n ↦ ringOpenPartitionJointLaw (W:=W n) (P n) (e n)
            (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n)) atTop
            (𝓝 (proportionalRingOpenPartitionPoissonLaw p))

theorem bulkProportionalRingOpenPartitionLimit_of_ring_and_densityLower
    (hRing : BulkProportionalRingPartitionLimit.{u})
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkProportionalRingOpenPartitionLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hP z hz
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let μ n := matrixLaw (W n) (L n)
  let U (n : ℕ) := openCutConfiguration (W:=W n) (L:=L n) (s n) (z n)
  let V (n : ℕ) := ringPartitionConfiguration (W:=W n) (P n) (e n) (s n) (z n)
  have hU n : Measurable (U n) := measurable_openCutConfiguration (s n) (z n)
  have hV n : Measurable (V n) := measurable_ringPartitionConfiguration (P n) (e n) (s n) (z n)
  let T := independentProportionalPlanarPoissonLaw p
  let Q := T.map withSuperposedSpectrum
  have hQ : (Q : Measure (Option I→PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen :=
    innerRegular_probabilityMeasure_map_continuous T continuous_withSuperposedSpectrum
      (independentProportionalPlanarPoissonLaw_innerRegular p)
  have hWeak : Tendsto (fun n ↦ observationLaw (μ n) (hV n)) atTop (𝓝 Q) :=
    hRing δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hP z hz
  have hGap (f : PlanarLaplaceTest) : Tendsto (fun n ↦
      ∫ A,|(laplace (U n A) f:ℝ)-(laplace (V n A none) f:ℝ)| ∂μ n) atTop (𝓝 0) := by
    refine (tendsto_integral_abs_singleCutLaplaceDifference hLower hδ hδ' W L
      hW hL hN hScale z hz f).congr' (Eventually.of_forall fun n ↦ ?_)
    apply integral_congr_ae
    exact ae_of_all _ (fun _ ↦ abs_sub_comm _ _)
  have hBoth := tendsto_jointAddedSpectrumObservationLaw μ U V hU hV (fun q ↦ q none)
    (continuous_apply none) Q hQ hWeak hGap
  have hEq : Q.map duplicateParentSpectrum=proportionalRingOpenPartitionPoissonLaw p := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map continuous_duplicateParentSpectrum.measurable continuous_withSuperposedSpectrum.measurable
  change Tendsto (fun n ↦ ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n)) atTop
    (𝓝 (proportionalRingOpenPartitionPoissonLaw p))
  rw [← hEq]
  exact hBoth

end NHBandPoisson
