module

public import NHBandPoisson.PoissonPrescribedTraceGrowingWindow

/-! In the full Poisson regime, prescribing the trace in a growing unfolded
window gives the same local point-process limit for periodic and open boxes. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

/-- Law of the spectrum at bulk center `z` with normalized trace prescribed as `t`. -/
def traceConditionedSpectralPointProcessLaw {W L : ℕ}
    (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M] (z t : ℂ) :
    ProbabilityMeasure PlanarVagueMeasure :=
  scaledBandSpectralPointProcessLaw (traceConditionedMatrixKernel M t)
    (Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)) z

/-- The Poisson limit along arbitrary sequences of bulk centers and admissible prescribed traces. -/
def BulkPrescribedTracePoissonLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ R : ℕ → ℝ, (∀ n, 1 ≤ R n) →
    Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0) →
    ∀ z t : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
    (∀ n, ‖(Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n)):ℂ)*t n‖ ≤ R n) →
    Tendsto (fun n ↦ traceConditionedSpectralPointProcessLaw (centeredRingLaw (W n) (L n))
      (z n) (t n)) atTop (𝓝 unitPlanarPoissonLaw) ∧
    Tendsto (fun n ↦ traceConditionedSpectralPointProcessLaw (centeredOpenLaw (W n) (L n))
      (z n) (t n)) atTop (𝓝 unitPlanarPoissonLaw)

set_option maxHeartbeats 3000000 in
theorem bulkPrescribedTracePoissonLimit_of_theorem1_4 (h : Theorem1_4) :
    BulkPrescribedTracePoissonLimit := by
  obtain ⟨ν',hν',hCentered⟩ := traceCenteredBulkPoissonPointProcessLimit_of_theorem1_4 h
  obtain ⟨ν,hν,hMain⟩ := h
  have hEq {μ : ℕ → ℂ → ℝ} (hμ : IsBulkMeanDensity μ)
      {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {W : ℕ} (hW : 1 ≤ W)
      {z : ℂ} (hz : z ∈ bulk ε) : μ W z = bulkMeanDensityLimit W z :=
    tendsto_nhds_unique ((hμ W hW ε hε hε').tendsto_at hz)
      ((isBulkMeanDensity_bulkMeanDensityLimit W hW ε hε hε').tendsto_at hz)
  have hLower (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk ε, c ≤ bulkMeanDensityLimit W z := by
    obtain ⟨c,hc,hcν⟩ := (hMain ε hε hε').1
    exact ⟨c,hc,fun W hW z hz ↦ (hcν W hW z hz).trans_eq (hEq hν hε hε' hW hz)⟩
  intro δ hδ hδ' W L hW hL hN hScale R hR hGrowth z t hz ht
  have hHalf : δ/2 < 1 := by linarith
  constructor
  · apply tendsto_traceConditionedSpectrum_of_growingWindow hLower W L
      (fun n ↦ centeredRingLaw (W n) (L n)) hδ hδ' hW hL hN _ R hR hGrowth z t hz ht
    intro v hv
    refine (hCentered (δ/2) (half_pos hδ) hHalf W L v hW hL hv hN hScale).1.congr fun n ↦ ?_
    rw [centeredRingSpectralPointProcessLaw,hEq hν' (half_pos hδ) hHalf (hW n) (hv n)]
  · apply tendsto_traceConditionedSpectrum_of_growingWindow hLower W L
      (fun n ↦ centeredOpenLaw (W n) (L n)) hδ hδ' hW hL hN _ R hR hGrowth z t hz ht
    intro v hv
    refine (hCentered (δ/2) (half_pos hδ) hHalf W L v hW hL hv hN hScale).2.congr fun n ↦ ?_
    rw [centeredOpenSpectralPointProcessLaw,hEq hν' (half_pos hδ) hHalf (hW n) (hv n)]

end NHBandPoisson
