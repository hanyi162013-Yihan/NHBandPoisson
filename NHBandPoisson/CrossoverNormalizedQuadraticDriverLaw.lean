module

public import NHBandPoisson.CrossoverHierarchicalFrameDrivers
public import NHBandPoisson.CrossoverQuadraticReadoutProbabilityTransfer

/-! The normalized positive quadratic law can be pulled back to the
recursive driver space using the exact return-density weight. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexOrder

namespace NHBandPoisson

local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k
local notation "X[" n "," k "]" => Fin n → HermitianMatrixCoordinates k

def crossoverClosedDriverFrame {n k : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p : P[n,k]) : X[n,k] := (crossoverHierarchicalFrameDriverReadout K k p).1

theorem measurePreserving_crossoverClosedDriverFrame (n k : ℕ) (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) :
    MeasurePreserving (crossoverClosedDriverFrame (n := n) (k := k) (ginibreCyclicComplexRowCovariance n q W))
      (crossoverHierarchicalFrameDriverLaw n q W k) (ginibreFrameHierarchicalLaw n q W hK k) := by
  let K := ginibreCyclicComplexRowCovariance n q W
  let T := crossoverHierarchicalFrameDriverReadout K k
  have hT : Measurable T := measurable_crossoverHierarchicalFrameDriverReadout K k
  refine ⟨measurable_fst.comp hT, ?_⟩
  change (crossoverHierarchicalFrameDriverLaw n q W k).map (Prod.fst ∘ T) = _
  rw [← Measure.map_map measurable_fst hT, show (crossoverHierarchicalFrameDriverLaw n q W k).map T = _ from
    map_crossoverHierarchicalFrameDriverReadout n q W hK k]
  exact map_fst_crossoverHierarchicalFrameCoupling n q W hK k

def crossoverNormalizedQuadraticDriverLaw (k n : ℕ) (q W : ℝ)
    (hFin : ginibreFrameQuadraticTangentMeasure k n q W univ < ⊤) : Measure P[n,k+1] :=
  let K := ginibreCyclicComplexRowCovariance n q W
  let A := crossoverQuadraticFrameArrayMeasure k n q W hFin
  A.mass⁻¹ • (crossoverHierarchicalFrameDriverLaw n q W (k + 1)).withDensity
    (ginibreFrameHierarchicalDensity n q W (k + 1) ∘ crossoverClosedDriverFrame K)

theorem measurePreserving_crossoverNormalizedQuadraticDriverLaw
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (k n : ℕ) (hFin : ginibreFrameQuadraticTangentMeasure k n q W univ < ⊤) :
    MeasurePreserving (crossoverClosedDriverFrame (n := n) (k := k + 1)
      (ginibreCyclicComplexRowCovariance n q W))
      (crossoverNormalizedQuadraticDriverLaw k n q W hFin)
      (crossoverNormalizedQuadraticReadoutLaw k n q W hFin : Measure X[n,k+1]) := by
  let K := ginibreCyclicComplexRowCovariance n q W
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  let R := crossoverClosedDriverFrame (n := n) (k := k + 1) K
  let μ := crossoverHierarchicalFrameDriverLaw n q W (k + 1)
  let ν := ginibreFrameHierarchicalLaw n q W hK (k + 1)
  let d := ginibreFrameHierarchicalDensity n q W (k + 1)
  let A := crossoverQuadraticFrameArrayMeasure k n q W hFin
  have hd : Measurable d := measurable_ginibreFrameHierarchicalDensity _ _ _
  have hR : MeasurePreserving R μ ν := measurePreserving_crossoverClosedDriverFrame n (k + 1) q W hK
  refine ⟨hR.measurable, ?_⟩
  rw [crossoverNormalizedQuadraticReadoutLaw_toMeasure hq hδ hδ' hBulk hW]
  change (A.mass⁻¹ • μ.withDensity (d ∘ R)).map R = A.mass⁻¹ • ν.withDensity d
  rw [Measure.map_smul _ hR.measurable.aemeasurable]
  congr 1
  ext t ht
  rw [Measure.map_apply hR.measurable ht, withDensity_apply _ (hR.measurable ht), withDensity_apply _ ht]
  have h := setLIntegral_map (μ := μ) ht hd hR.measurable
  rw [hR.map_eq] at h
  exact h.symm

set_option maxHeartbeats 8500000 in
theorem tendsto_crossoverNormalizedQuadraticDriverLaw_event_zero
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (s : ∀ n, Set P[l n,k+1]) (hs : ∀ n, MeasurableSet (s n))
    (hS : Tendsto (fun n ↦ crossoverHierarchicalFrameDriverLaw (l n) (q n) (W n) (k + 1) (s n))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n) (s n)) atTop (𝓝 0) := by
  let hK (n : ℕ) := (ginibreCyclicComplexRowCovariance_bounds (hq n) hδ (hBulk n) (hW n) (l n)).1
  let μ (n : ℕ) := crossoverHierarchicalFrameDriverLaw (l n) (q n) (W n) (k + 1)
  let ν (n : ℕ) := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k + 1)
  let d (n : ℕ) := ginibreFrameHierarchicalDensity (l n) (q n) (W n) (k + 1)
  let R (n : ℕ) := crossoverClosedDriverFrame (n := l n) (k := k + 1)
    (ginibreCyclicComplexRowCovariance (l n) (q n) (W n))
  let A (n : ℕ) := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)
  let c (n : ℕ) : ℝ≥0∞ := ↑((A n).mass⁻¹)
  have hR (n : ℕ) : MeasurePreserving (R n) (μ n) (ν n) :=
    measurePreserving_crossoverClosedDriverFrame (l n) (k + 1) (q n) (W n) (hK n)
  have hd (n : ℕ) : Measurable (d n) := measurable_ginibreFrameHierarchicalDensity _ _ _
  obtain ⟨P₀, hP, hLim⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hτ hRatio k
  have hMass : Tendsto (fun n ↦ (A n).mass) atTop (𝓝 P₀.mass) := by
    simpa only [A, Function.comp_def, crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hLim hFin).1
  have hPos : 0 < P₀.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff P₀).mpr hP)
  obtain ⟨m, hm, hmP⟩ := exists_between hPos
  have hC : ∀ᶠ n in atTop, c n ≤ (↑(m⁻¹) : ℝ≥0∞) := by
    filter_upwards [hMass.eventually_const_le hmP] with n hn
    exact ENNReal.coe_le_coe.mpr (inv_anti₀ hm hn)
  obtain ⟨B, hB, hD⟩ := exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le
    (H := τ + 1) hδ hδ' (k + 1) 2
  have hWeight : ∀ᶠ n in atTop, (∫⁻ p, ((d n ∘ R n) p) ^ (2 : ℕ) ∂μ n) ≤ B := by
    filter_upwards [hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)] with n hn
    calc
      _ = ∫⁻ x, (d n x) ^ (2 : ℕ) ∂ν n := (hR n).lintegral_comp ((hd n).pow_const 2)
      _ ≤ _ := hD (hq n) (hBulk n) (hW n) hn
  have h := tendsto_scaled_withDensity_apply_zero μ (fun n ↦ d n ∘ R n)
    (fun n ↦ (hd n).comp (hR n).measurable) s hs c hB ENNReal.coe_ne_top hWeight hC hS
  refine h.congr fun n ↦ ?_
  unfold crossoverNormalizedQuadraticDriverLaw
  rw [Measure.coe_nnreal_smul_apply]

end NHBandPoisson
