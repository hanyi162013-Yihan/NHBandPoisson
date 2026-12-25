module

public import NHBandPoisson.AffineFractionMarkReadout
public import NHBandPoisson.BulkAffineMarkedSwitchLaw
public import NHBandPoisson.PoissonSparseSwitchWindowLimit

/-! Pooling centered fractional switch marks is continuous on each
fixed family of windows, so the ordered spectral coupling gives the
same pooled Poisson observation in the two matrix views. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open FiniteBorelObservation PlanarPoissonSample

set_option synthInstance.maxSize 1024

def normalizeAndPoolSwitchObservations {I : Type*} [Fintype I] (a r : I → ℝ)
    (M : I → Bool → FiniteBorelObservation SegmentSwitchMark) (v : Bool) :
    FiniteBorelObservation SegmentSwitchMark :=
  finiteSum (fun i ↦ pushforward (normalizeAffineSwitchFractionMark (a i) (r i)) (M i v))

theorem continuous_normalizeAndPoolSwitchObservations {I : Type*} [Fintype I] (a r : I → ℝ) :
    Continuous (normalizeAndPoolSwitchObservations a r) := by
  apply continuous_pi
  intro v
  apply continuous_finiteSum.comp
  apply continuous_pi
  intro i
  apply isEmbedding_finiteMeasure.isInducing.continuous_iff.mpr
  exact (FiniteMeasure.continuous_map (continuous_normalizeAffineSwitchFractionMark (a i) (r i))).comp
    (isEmbedding_finiteMeasure.continuous.comp ((continuous_apply v).comp (continuous_apply i)))

def bandJointSparseSwitchObservation {I : Type*} [Fintype I] {W L : ℕ} (s : ℝ) (z : ℂ) (a r : I → ℝ)
    (A : BandMatrix W L) : Bool → FiniteBorelObservation SegmentSwitchMark :=
  normalizeAndPoolSwitchObservations a r (bandJointAffineMarkedSwitchObservation s z (Complex.ofReal ∘ a) (fun _ ↦ 1) r A)

theorem measurable_bandJointSparseSwitchObservation {I : Type*} [Fintype I] {W L : ℕ}
    (s : ℝ) (z : ℂ) (a r : I → ℝ) :
    Measurable (bandJointSparseSwitchObservation (W := W) (L := L) s z a r) :=
  (continuous_normalizeAndPoolSwitchObservations a r).measurable.comp
    (measurable_bandJointAffineMarkedSwitchObservation _ _ _ _ _)

def bandJointSparseSwitchProbability {I : Type*} [Fintype I] {W L : ℕ} (s : ℝ) (z : ℂ)
    (a r : I → ℝ) : ProbabilityMeasure (Bool → FiniteBorelObservation SegmentSwitchMark) :=
  observationLaw (matrixLaw W L) (measurable_bandJointSparseSwitchObservation s z a r)

def diagonalSparseSwitchProbability (P : ProbabilityMeasure (FiniteBorelObservation SegmentSwitchMark)) :
    ProbabilityMeasure (Bool → FiniteBorelObservation SegmentSwitchMark) :=
  P.map (fun m (_ : Bool) ↦ m)

theorem continuous_diagonalSparseSwitchProbability : Continuous diagonalSparseSwitchProbability :=
  ProbabilityMeasure.continuous_map (continuous_pi fun _ ↦ continuous_id)

theorem poisson_normalizeAndPoolSwitchObservations_eq {I : Type*} [Fintype I]
    (a r : I → ℝ) (hr : ∀ i, 0 < r i) (p : State) :
    normalizeAndPoolSwitchObservations a r
        (poissonDiagonalAffineMarkedSwitchObservation (Complex.ofReal ∘ a) (fun _ ↦ 1) r p) =
      fun _ : Bool ↦ poissonSparseSwitchObservation a r p := by
  funext v
  unfold normalizeAndPoolSwitchObservations poissonSparseSwitchObservation
  congr 1
  funext i
  simpa only [poissonDiagonalAffineMarkedSwitchObservation,Function.comp_apply,inv_one,one_mul] using
    normalizedAffinePoissonFractionMarkObservation_eq (a := a i) (hr i) p

set_option maxHeartbeats 19000000 in
theorem tendsto_bandJointSparseSwitchProbability
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Fintype I]
    (a r : I → ℝ) (hr : ∀ i, 0 < r i) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ bandJointSparseSwitchProbability (W := W n) (L := L n) (s n) (z n) a r)
      atTop (𝓝 (diagonalSparseSwitchProbability (poissonSparseSwitchProbability a r))) := by
  intro s
  let A := Complex.ofReal ∘ a
  let U (_ : I) := (1:ℂ)
  let F := normalizeAndPoolSwitchObservations a r
  have hF : Continuous F := continuous_normalizeAndPoolSwitchObservations a r
  have h := tendsto_bandJointMovingAffineMarkedSwitchLaw hOrder hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ A) (fun _ ↦ U) (fun _ ↦ r) (fun _ _ ↦ by simp [U]) (fun _ ↦ hr)
    A U r (fun _ ↦ by simp [U]) hr (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)
  have hConv := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp h
  have hTarget : (poissonDiagonalAffineMarkedSwitchLaw A U r).map F =
      diagonalSparseSwitchProbability (poissonSparseSwitchProbability a r) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (law.map (poissonDiagonalAffineMarkedSwitchObservation A U r)).map F =
      (law.map (poissonSparseSwitchObservation a r)).map (fun m (_ : Bool) ↦ m)
    have hD : Measurable (fun m : FiniteBorelObservation SegmentSwitchMark ↦ fun _ : Bool ↦ m) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [Measure.map_map hF.measurable (measurable_poissonDiagonalAffineMarkedSwitchObservation _ _ _),
      Measure.map_map hD (measurable_poissonSparseSwitchObservation a r)]
    exact congrArg (fun g : State → Bool → FiniteBorelObservation SegmentSwitchMark ↦ law.map g)
      (funext (poisson_normalizeAndPoolSwitchObservations_eq a r hr))
  rw [hTarget] at hConv
  refine hConv.congr ?_
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.map (bandJointAffineMarkedSwitchObservation (s n) (z n) A U r)
    (matrixLaw (W n) (L n))).map F =
      Measure.map (bandJointSparseSwitchObservation (s n) (z n) a r) (matrixLaw (W n) (L n))
  rw [Measure.map_map hF.measurable (measurable_bandJointAffineMarkedSwitchObservation _ _ _ _ _)]
  rfl

end NHBandPoisson
