module

public import NHBandPoisson.RingOpenTraceCenteredLaw

/-! The periodic matrix and its open cut, centered by their common
trace, converge jointly to the same unit Poisson configuration. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 4200000 in
theorem tendsto_ringOpenTraceCenteredReadout_of_bounded_scale
    (P : ℕ → ProbabilityMeasure ((ℂ × PlanarVagueMeasure) × PlanarVagueMeasure))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ᶠ n in atTop, r n ≤ C) (hP : Tendsto P atTop (𝓝 ringOpenTracePoissonLaw)) :
    Tendsto (fun n ↦ (P n).map (ringOpenTraceCenteredReadout (r n))) atTop (𝓝 ringOpenTracePoissonLaw) := by
  let r' (n : ℕ) := min (r n) C
  have hEq : (fun n ↦ (P n).map (ringOpenTraceCenteredReadout (r' n))) =ᶠ[atTop]
      (fun n ↦ (P n).map (ringOpenTraceCenteredReadout (r n))) :=
    hBound.mono fun n hn ↦ congrArg (fun u ↦ (P n).map (ringOpenTraceCenteredReadout u)) (min_eq_left hn)
  apply Tendsto.congr' hEq
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨r₀,_,ψ,hψ,hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := C)).isSeqCompact
    (x := r' ∘ φ) (fun n ↦ ⟨le_min (hr (φ n)) hC,min_le_right _ _⟩)
  have hP' := hP.comp (hφ.comp hψ.tendsto_atTop)
  let T (p : ℝ × ProbabilityMeasure ((ℂ × PlanarVagueMeasure) × PlanarVagueMeasure)) :=
    p.2.map (ringOpenTraceCenteredReadout p.1)
  have hT : Continuous T :=
    continuous_probabilityMeasure_map_family continuous_ringOpenTraceCenteredReadout
  have h := (hT.tendsto (r₀,ringOpenTracePoissonLaw)).comp (hR.prodMk_nhds hP')
  change Tendsto _ atTop (𝓝 (ringOpenTracePoissonLaw.map (ringOpenTraceCenteredReadout r₀))) at h
  rw [ringOpenTracePoissonLaw_map_centered] at h
  exact ⟨ψ,h⟩

def BulkRingOpenTraceCenteredPoissonLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ringOpenTraceCenteredSpectralLaw (W n) (L n)
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n)) atTop
      (𝓝 ringOpenTracePoissonLaw)

theorem bulkRingOpenTraceCenteredPoissonLimit_of_jointVague
    (hPair : BulkRingOpenPoissonJointVagueLimit) (hPoisson : Theorem1_4) :
    BulkRingOpenTraceCenteredPoissonLimit := by
  obtain ⟨ν,hν,hTrace⟩ := bulkPoissonTraceIndependence_of_theorem1_4 hPoisson
  intro δ hδ hδ' W L z hW hL hz hN hScale
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let r (n : ℕ) := s n*Real.sqrt (traceShiftVariance (W n) (L n):ℝ)
  have hOriginal : Tendsto (fun n ↦ ringOpenTraceSpectralLaw (W n) (L n) (s n) (z n))
      atTop (𝓝 ringOpenTracePoissonLaw) :=
    tendsto_ringOpenTraceSpectralLaw_of_jointVague hPair hν hTrace hδ hδ' W L z hW hL hz hN hScale
  obtain ⟨C,hC⟩ := eventually_unfoldedTraceShiftVariance_le_const isBulkMeanDensity_bulkMeanDensityLimit
    hδ hδ' W L z hW hL hz hN hScale
  have hr (n : ℕ) : 0 ≤ r n := by dsimp [r,s]; positivity
  have hBound : ∀ᶠ n in atTop, r n ≤ Real.sqrt (max C 0) := by
    filter_upwards [hC] with n hn
    have hSq : (r n)^2 ≤ max C 0 := by
      change (s n*Real.sqrt (traceShiftVariance (W n) (L n):ℝ))^2 ≤ _
      rw [mul_pow,Real.sq_sqrt (traceShiftVariance (W n) (L n)).coe_nonneg]
      exact hn.trans (le_max_left _ _)
    simpa only [Real.sqrt_sq (hr n)] using Real.sqrt_le_sqrt hSq
  refine (tendsto_ringOpenTraceCenteredReadout_of_bounded_scale _ r hr (Real.sqrt_nonneg _) hBound hOriginal).congr
    fun n ↦ ?_
  have hL' : 0 < L n := by have := hL n; omega
  exact (ringOpenTraceCenteredSpectralLaw_eq_map (hW n) hL' (s n) (z n)).symm

end NHBandPoisson

