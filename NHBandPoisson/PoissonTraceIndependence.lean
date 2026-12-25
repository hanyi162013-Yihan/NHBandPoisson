module

public import NHBandPoisson.MatrixTraceSpectralPointProcessLaw
public import NHBandPoisson.PoissonTraceCenteredLimit

/-! The standardized trace and the unfolded original spectrum converge
jointly to independent circular Gaussian and planar Poisson laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

def BulkPoissonTraceIndependence (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ traceSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop
      (𝓝 ((circularGaussianProbability 1).prod unitPlanarPoissonLaw)) ∧
    Tendsto (fun n ↦ traceSpectralPointProcessLaw (openMatrixLaw (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop
      (𝓝 ((circularGaussianProbability 1).prod unitPlanarPoissonLaw))

set_option maxHeartbeats 4050000 in
theorem bulkPoissonTraceIndependence_of_traceCenteredPointProcess
    {ν : ℕ → ℂ → ℝ} (hν : IsBulkMeanDensity ν)
    (h : TraceCenteredBulkPoissonPointProcessLimit ν) :
    BulkPoissonTraceIndependence ν := by
  intro δ hδ hδ' W L z hW hL hz hN hScale
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
  let r (n : ℕ) := s n*Real.sqrt (traceShiftVariance (W n) (L n):ℝ)
  obtain ⟨C,hC⟩ := eventually_unfoldedTraceShiftVariance_le_const hν hδ hδ' W L z hW hL hz hN hScale
  have hr (n : ℕ) : 0 ≤ r n := by dsimp [r,s]; positivity
  have hR : ∀ᶠ n in atTop, r n ≤ Real.sqrt (max C 0) := by
    filter_upwards [hC] with n hn
    have hSq : (r n)^2 ≤ max C 0 := by
      change (s n*Real.sqrt (traceShiftVariance (W n) (L n):ℝ))^2 ≤ max C 0
      rw [mul_pow,Real.sq_sqrt (traceShiftVariance (W n) (L n)).coe_nonneg]
      exact hn.trans (le_max_left _ _)
    simpa only [Real.sqrt_sq (hr n)] using Real.sqrt_le_sqrt hSq
  have hL' (n : ℕ) : 0 < L n := by have := hL n; omega
  obtain ⟨hRing,hOpen⟩ := h δ hδ hδ' W L z hW hL hz hN hScale
  constructor
  · refine (tendsto_gaussianTraceTranslatedPlanarLaw
      (fun n ↦ centeredRingSpectralPointProcessLaw ν (W n) (L n) (z n)) r hRing hr
      (Real.sqrt_nonneg _) hR).congr fun n ↦ ?_
    refine (traceSpectralPointProcessLaw_addTraceShift_eq_gaussian (hW n) (hL' n)
      (centeredRingLaw (W n) (L n)) (ae_matrixMeanTrace_centeredRingLaw (hW n) (hL' n))
      (s n) (z n)).symm.trans ?_
    apply ProbabilityMeasure.toMeasure_injective
    exact congrArg (Measure.map _) (matrixLaw_eq_map_independentTraceShift (hW n) (hL' n)).symm
  · refine (tendsto_gaussianTraceTranslatedPlanarLaw
      (fun n ↦ centeredOpenSpectralPointProcessLaw ν (W n) (L n) (z n)) r hOpen hr
      (Real.sqrt_nonneg _) hR).congr fun n ↦ ?_
    refine (traceSpectralPointProcessLaw_addTraceShift_eq_gaussian (hW n) (hL' n)
      (centeredOpenLaw (W n) (L n)) (ae_matrixMeanTrace_centeredOpenLaw (hW n) (hL' n))
      (s n) (z n)).symm.trans ?_
    apply ProbabilityMeasure.toMeasure_injective
    exact congrArg (Measure.map _) (openMatrixLaw_eq_map_independentTraceShift (hW n) (hL' n)).symm

theorem bulkPoissonTraceIndependence_of_theorem1_4 (h : Theorem1_4) :
    ∃ ν, IsBulkMeanDensity ν ∧ BulkPoissonTraceIndependence ν := by
  obtain ⟨ν,hν,hP⟩ := traceCenteredBulkPoissonPointProcessLimit_of_theorem1_4 h
  exact ⟨ν,hν,bulkPoissonTraceIndependence_of_traceCenteredPointProcess hν hP⟩

end NHBandPoisson

