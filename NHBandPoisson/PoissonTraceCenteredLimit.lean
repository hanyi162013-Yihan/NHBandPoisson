module

public import NHBandPoisson.PoissonRemoveBoundedTraceShift
public import NHBandPoisson.PeriodicPartitionLeafApproximationScale

/-! The trace-centered periodic and open ensembles have the Poisson
point-process limit in the full regime of Theorem 1.4. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology NNReal

namespace NHBandPoisson

def centeredRingSpectralPointProcessLaw (ν : ℕ → ℂ → ℝ) (W L : ℕ) (z : ℂ) :
    ProbabilityMeasure PlanarVagueMeasure :=
  scaledBandSpectralPointProcessLaw (centeredRingLaw W L) (Real.sqrt (((W*L:ℕ):ℝ)*ν W z)) z

def centeredOpenSpectralPointProcessLaw (ν : ℕ → ℂ → ℝ) (W L : ℕ) (z : ℂ) :
    ProbabilityMeasure PlanarVagueMeasure :=
  scaledBandSpectralPointProcessLaw (centeredOpenLaw W L) (Real.sqrt (((W*L:ℕ):ℝ)*ν W z)) z

theorem unfoldedTraceShiftVariance_eq (ν : ℝ) (hν : 0 ≤ ν) {W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) :
    (Real.sqrt (((W*L:ℕ):ℝ)*ν))^2*(traceShiftVariance W L:ℝ) = ν/(6*(W:ℝ)) := by
  rw [Real.sq_sqrt (mul_nonneg (by positivity) hν), traceShiftVariance_eq hW hL]
  have hN' : (((W*L:ℕ):ℝ)) ≠ 0 := by exact_mod_cast (Nat.mul_pos hW hL).ne'
  have hW' : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  simp only [NNReal.coe_div, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
  field_simp [hN',hW']

theorem tendsto_unfoldedTraceShiftVariance_zero
    {ν : ℕ → ℂ → ℝ} (hν : IsBulkMeanDensity ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hz : ∀ n, z n ∈ bulk δ) (hWidth : Tendsto W atTop atTop)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n)))^2*
      (traceShiftVariance (W n) (L n):ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hUpper⟩ := eventually_bulkMeanDensityLimit_le_const hδ hδ' W L hW hL hN hScale
  have hDen (n : ℕ) : ν (W n) (z n) = bulkMeanDensityLimit (W n) (z n) :=
    tendsto_nhds_unique ((hν _ (hW n) _ hδ hδ').tendsto_at (hz n))
      ((isBulkMeanDensity_bulkMeanDensityLimit _ (hW n) _ hδ hδ').tendsto_at (hz n))
  have hν₀ (n : ℕ) : 0 ≤ ν (W n) (z n) :=
    ge_of_tendsto ((hν _ (hW n) _ hδ hδ').tendsto_at (hz n))
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have hB : Tendsto (fun n ↦ (C/6)/(W n:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (C/6)).comp hWidth
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hB
  filter_upwards [hUpper] with n hn
  have hPosW : 0 < W n := hW n
  have hPosL : 0 < L n := by have := hL n; omega
  rw [unfoldedTraceShiftVariance_eq _ (hν₀ n) hPosW hPosL]
  have hBound : ν (W n) (z n) ≤ C := (hDen n).trans_le (hn _ (hz n))
  have h := div_le_div_of_nonneg_right hBound (show 0 ≤ 6*(W n:ℝ) by positivity)
  rw [div_div]
  exact h

theorem eventually_unfoldedTraceShiftVariance_le_const
    {ν : ℕ → ℂ → ℝ} (hν : IsBulkMeanDensity ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hz : ∀ n, z n ∈ bulk δ) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n)))^2*
      (traceShiftVariance (W n) (L n):ℝ) ≤ C := by
  obtain ⟨C,_,hUpper⟩ := eventually_bulkMeanDensityLimit_le_const hδ hδ' W L hW hL hN hScale
  refine ⟨C/6,?_⟩
  filter_upwards [hUpper] with n hn
  have hT := (hν _ (hW n) _ hδ hδ').tendsto_at (hz n)
  have hDen : ν (W n) (z n) = bulkMeanDensityLimit (W n) (z n) :=
    tendsto_nhds_unique hT
      ((isBulkMeanDensity_bulkMeanDensityLimit _ (hW n) _ hδ hδ').tendsto_at (hz n))
  have hν₀ : 0 ≤ ν (W n) (z n) :=
    ge_of_tendsto hT (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have hPosW : 0 < W n := hW n
  have hPosL : 0 < L n := by have := hL n; omega
  have hW' : (1:ℝ) ≤ (W n:ℝ) := by exact_mod_cast hW n
  rw [unfoldedTraceShiftVariance_eq _ hν₀ hPosW hPosL]
  calc
    _ ≤ ν (W n) (z n)/6 := div_le_div_of_nonneg_left hν₀ (by norm_num)
      (by nlinarith only [hW'])
    _ ≤ C/6 := div_le_div_of_nonneg_right (hDen.trans_le (hn _ (hz n))) (by norm_num)

def TraceCenteredBulkPoissonPointProcessLimit (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ centeredRingSpectralPointProcessLaw ν (W n) (L n) (z n)) atTop
      (𝓝 unitPlanarPoissonLaw) ∧
    Tendsto (fun n ↦ centeredOpenSpectralPointProcessLaw ν (W n) (L n) (z n)) atTop
      (𝓝 unitPlanarPoissonLaw)

def CenteredBulkPoissonPointProcessLimit (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ centeredRingSpectralPointProcessLaw ν (W n) (L n) (z n)) atTop
      (𝓝 unitPlanarPoissonLaw) ∧
    Tendsto (fun n ↦ centeredOpenSpectralPointProcessLaw ν (W n) (L n) (z n)) atTop
      (𝓝 unitPlanarPoissonLaw)

theorem traceCenteredBulkPoissonPointProcessLimit_of_theorem1_4 (h : Theorem1_4) :
    ∃ ν, IsBulkMeanDensity ν ∧ TraceCenteredBulkPoissonPointProcessLimit ν := by
  obtain ⟨ν,hν,hRing⟩ := theorem1_4_pointProcess_of_laplace h
  obtain ⟨ν',hν',hOpen⟩ := openChainPoissonLimit_of_theorem1_4 h
  refine ⟨ν,hν,?_⟩
  intro δ hδ hδ' W L z hW hL hz hN hScale
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
  let σ (n : ℕ) := traceShiftVariance (W n) (L n)
  have hL' (n : ℕ) : 0 < L n := by have := hL n; omega
  obtain ⟨C,hBound⟩ := eventually_unfoldedTraceShiftVariance_le_const hν hδ hδ' W L z hW hL hz hN hScale
  constructor
  · apply tendsto_scaledBandSpectralPointProcessLaw_remove_boundedTraceShift W L
      (fun n ↦ centeredRingLaw (W n) (L n)) σ s z hBound
    refine (hRing δ hδ hδ' W L z hW hL hz hN hScale).congr fun n ↦ ?_
    change scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) (s n) (z n) = _
    apply ProbabilityMeasure.toMeasure_injective
    exact congrArg (Measure.map _) (matrixLaw_eq_map_independentTraceShift (hW n) (hL' n))
  · apply tendsto_scaledBandSpectralPointProcessLaw_remove_boundedTraceShift W L
      (fun n ↦ centeredOpenLaw (W n) (L n)) σ s z hBound
    refine ((hOpen δ hδ hδ' W L hW hL hN hScale).2 z hz).congr fun n ↦ ?_
    have hEq : ν' (W n) (z n) = ν (W n) (z n) :=
      tendsto_nhds_unique ((hν' _ (hW n) _ hδ hδ').tendsto_at (hz n))
        ((hν _ (hW n) _ hδ hδ').tendsto_at (hz n))
    rw [openSpectralPointProcessLaw, hEq]
    apply ProbabilityMeasure.toMeasure_injective
    exact congrArg (Measure.map _) (openMatrixLaw_eq_map_independentTraceShift (hW n) (hL' n))

theorem centeredBulkPoissonPointProcessLimit_of_theorem1_4 (h : Theorem1_4) :
    ∃ ν, IsBulkMeanDensity ν ∧ CenteredBulkPoissonPointProcessLimit ν := by
  obtain ⟨ν,hν,hP⟩ := traceCenteredBulkPoissonPointProcessLimit_of_theorem1_4 h
  exact ⟨ν,hν,fun δ hδ hδ' W L z hW hL hz _ hN hScale ↦
    hP δ hδ hδ' W L z hW hL hz hN hScale⟩

end NHBandPoisson

