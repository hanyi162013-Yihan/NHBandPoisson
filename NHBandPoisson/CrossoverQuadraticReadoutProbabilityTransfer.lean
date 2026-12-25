module

public import NHBandPoisson.CrossoverWeightedProbabilityTransfer
public import NHBandPoisson.CrossoverQuadraticFrameAllRankLimit
public import NHBandPoisson.GinibreFrameQuadraticLawIdentification
public import NHBandPoisson.GinibreFrameTransferDensityMoments

/-! At critical width, events negligible for the hierarchical sampling
law are also negligible for the normalized positive quadratic reference. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

local notation "X[" k "," l "]" => Fin l → HermitianMatrixCoordinates (k + 1)
local notation "U[" k "," l "]" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

def crossoverNormalizedQuadraticReadoutLaw (k l : ℕ) (q W : ℝ)
    (hFin : ginibreFrameQuadraticTangentMeasure k l q W univ < ⊤) :
    ProbabilityMeasure X[k,l] :=
  (crossoverQuadraticFrameArrayMeasure k l q W hFin).normalize.map ginibreFrameQuadraticReadout

theorem crossoverNormalizedQuadraticReadoutLaw_toMeasure
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (k l : ℕ) (hFin : ginibreFrameQuadraticTangentMeasure k l q W univ < ⊤) :
    let _K := ginibreCyclicComplexRowCovariance l q W
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW l).1
    let A := crossoverQuadraticFrameArrayMeasure k l q W hFin
    (crossoverNormalizedQuadraticReadoutLaw k l q W hFin : Measure X[k,l]) =
      A.mass⁻¹ • ((ginibreFrameHierarchicalLaw l q W hK (k + 1)).withDensity
        (ginibreFrameHierarchicalDensity l q W (k + 1))) := by
  intro K hK A
  change ((A.normalize : Measure U[k,l]).map ginibreFrameQuadraticReadout) = _
  rw [A.toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFrameArrayMeasure_ne_zero k l q W hFin),
    Measure.map_smul _ measurable_ginibreFrameQuadraticReadout.aemeasurable]
  change A.mass⁻¹ • ((ginibreFrameQuadraticTangentMeasure k l q W).map ginibreFrameQuadraticReadout) = _
  rw [map_ginibreFrameQuadraticTangentMeasure_eq_hierarchical hq hδ hδ' hBulk hW]

set_option maxHeartbeats 4900000 in
theorem tendsto_crossoverNormalizedQuadraticReadoutLaw_event_zero
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (s : ∀ n, Set X[k,l n]) (hs : ∀ n, MeasurableSet (s n))
    (hS : Tendsto (fun n ↦ ginibreFrameHierarchicalLaw (l n) (q n) (W n)
      (ginibreCyclicComplexRowCovariance_bounds (hq n) hδ (hBulk n) (hW n) (l n)).1
      (k + 1) (s n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (crossoverNormalizedQuadraticReadoutLaw k (l n) (q n) (W n) (hFin n) :
      Measure X[k,l n]) (s n)) atTop (𝓝 0) := by
  let ν (n : ℕ) := ginibreFrameHierarchicalLaw (l n) (q n) (W n)
    (ginibreCyclicComplexRowCovariance_bounds (hq n) hδ (hBulk n) (hW n) (l n)).1 (k + 1)
  let d (n : ℕ) := ginibreFrameHierarchicalDensity (l n) (q n) (W n) (k + 1)
  let A (n : ℕ) := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)
  let c (n : ℕ) : ℝ≥0∞ := ↑((A n).mass⁻¹)
  obtain ⟨P, hP, hLim⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hτ hRatio k
  have hMass : Tendsto (fun n ↦ (A n).mass) atTop (𝓝 P.mass) := by
    simpa only [A, Function.comp_def, crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hLim hFin).1
  have hPos : 0 < P.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff P).mpr hP)
  obtain ⟨m, hm, hmP⟩ := exists_between hPos
  have hC : ∀ᶠ n in atTop, c n ≤ (↑(m⁻¹) : ℝ≥0∞) := by
    filter_upwards [hMass.eventually_const_le hmP] with n hn
    exact ENNReal.coe_le_coe.mpr (inv_anti₀ hm hn)
  obtain ⟨B, hB, hD⟩ := exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le
    (H := τ + 1) hδ hδ' (k + 1) 2
  have hD' : ∀ᶠ n in atTop, (∫⁻ x, d n x ^ (2 : ℕ) ∂ν n) ≤ B := by
    filter_upwards [hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)] with n hn
    exact hD (hq n) (hBulk n) (hW n) hn
  have hT := tendsto_scaled_withDensity_apply_zero ν d
    (fun n ↦ measurable_ginibreFrameHierarchicalDensity _ _ _) s hs c hB ENNReal.coe_ne_top hD' hC hS
  refine hT.congr fun n ↦ ?_
  rw [crossoverNormalizedQuadraticReadoutLaw_toMeasure (hq n) hδ hδ' (hBulk n) (hW n),
    Measure.coe_nnreal_smul_apply]

end NHBandPoisson
