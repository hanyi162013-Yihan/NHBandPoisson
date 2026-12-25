module

public import NHBandPoisson.CrossoverAdjacentQuarticMean
public import NHBandPoisson.CrossoverQuarticQuadraticConcentration
public import NHBandPoisson.GaussianQuarticIntegralContinuity

/-! The finite cyclic quartic mean converges to the stationary
two-site mean, and the actual quadratic reference has the same limit. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "E[" k "]" => EuclideanSpace ℝ (K[k] × Fin 2)
local notation "F[" k "," l "]" => Fin l → HermitianMatrixCoordinates (k + 1)

def crossoverStationaryQuarticMean (k : ℕ) (q : ℝ) : ℝ :=
  let v := crossoverScalarInfiniteVariance q
  let c := crossoverScalarARParameter q * v
  ∫ z : E[k], crossoverAdjacentGaussianQuartic k q (fun _ ↦ z)
    ∂multivariateGaussian 0 (crossoverAdjacentFrameCovariance K[k] v c)

set_option maxHeartbeats 8500000 in
theorem tendsto_crossoverUnrestrictedQuarticMean_div_width
    (q W : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ)) (k : ℕ) :
    Tendsto (fun n ↦ crossoverUnrestrictedQuarticMean k (l n + 1) (q n) / W n)
      atTop (𝓝 (τ * crossoverStationaryQuarticMean k q₀)) := by
  let L (n : ℕ) := l n + 1
  let w (n : ℕ) := crossoverScalarARWeight (q n) (L n)
  let v (n : ℕ) := crossoverScalarFilterVariance (L n) (w n)
  let c (n : ℕ) := crossoverScalarFilterAdjacentCovariance (L n) (w n)
  let v₀ := crossoverScalarInfiniteVariance q₀
  let c₀ := crossoverScalarARParameter q₀ * v₀
  let A (n : ℕ) := crossoverAdjacentFrameCovariance K[k] (v n) (c n)
  let A₀ := crossoverAdjacentFrameCovariance K[k] v₀ c₀
  have hq₀' : q₀ ≤ 1 - δ := le_of_tendsto hQL (Eventually.of_forall hBulk)
  have hVC := tendsto_crossoverScalarAR_unpinned_covariance hδ hδ' hq₀ hq₀' q hQL
    (Eventually.of_forall fun n ↦ ⟨hq n, hBulk n⟩) l hL
  have hA : Tendsto A atTop (𝓝 A₀) :=
    ((continuous_crossoverAdjacentFrameCovariance K[k]).tendsto (v₀, c₀)).comp (hVC.1.prodMk_nhds hVC.2)
  have hPSD (n : ℕ) (hn : 1 ≤ l n) : (A n).PosSemidef :=
    (map_crossoverAdjacentFrameGaussianReadout K[k] (hq n) hδ hδ' (hBulk n) hn (0 : Fin (L n))).1
  have hPSD₀ : A₀.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hA
    ((hL.eventually_ge_atTop 1).mono hPSD)
  let K (n : ℕ) : GaussianCovarianceCone (K[k] × Fin 2) :=
    if hn : 1 ≤ l n then ⟨A n, hPSD n hn⟩ else ⟨0, Matrix.PosSemidef.zero⟩
  let K₀ : GaussianCovarianceCone (K[k] × Fin 2) := ⟨A₀, hPSD₀⟩
  have hEq : ∀ᶠ n in atTop, (K n).val = A n := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    simp [K, hn]
  have hK : Tendsto K atTop (𝓝 K₀) := tendsto_subtype_rng.mpr (hA.congr' (hEq.mono fun _ h ↦ h.symm))
  let Q (n : ℕ) := crossoverAdjacentGaussianQuartic k (q n)
  let Q₀ := crossoverAdjacentGaussianQuartic k q₀
  have hQ : Tendsto Q atTop (𝓝 Q₀) := ((continuous_crossoverAdjacentGaussianQuartic k).tendsto q₀).comp hQL
  have hI : Tendsto (fun n ↦ ∫ z : E[k], Q n (fun _ ↦ z) ∂multivariateGaussian 0 (A n))
      atTop (𝓝 (crossoverStationaryQuarticMean k q₀)) := by
    have h := (continuous_gaussianQuarticIntegral.tendsto (Q₀, K₀)).comp (hQ.prodMk_nhds hK)
    refine h.congr' ?_
    filter_upwards [hEq] with n hn
    change (∫ z : E[k], Q n (fun _ ↦ z) ∂multivariateGaussian 0 (K n).val) = _
    rw [hn]
  refine (hRatio.mul hI).congr' ?_
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have h := crossoverUnrestrictedQuarticMean_eq_adjacentGaussian (hq n) hδ hδ' (hBulk n) hn k
  change crossoverUnrestrictedQuarticMean k (L n) (q n) =
    (L n : ℝ) * ∫ z : E[k], Q n (fun _ ↦ z) ∂multivariateGaussian 0 (A n) at h
  change (l n + 1 : ℝ) / W n * (∫ z : E[k], Q n (fun _ ↦ z) ∂multivariateGaussian 0 (A n)) =
    crossoverUnrestrictedQuarticMean k (L n) (q n) / W n
  rw [h, show (L n : ℝ) = (l n + 1 : ℝ) by simp only [L, Nat.cast_add, Nat.cast_one]]
  ring

set_option maxHeartbeats 7500000 in
theorem tendsto_crossoverNormalizedQuadraticReadoutLaw_quartic_stationary
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWinf : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (crossoverNormalizedQuadraticReadoutLaw k (l n) (q n) (W n) (hFin n) :
      Measure F[k,l n]) {z | ε < |crossoverCyclicFrameTaylorCoefficient (q n) 4
        (Real.sqrt (W n) • ginibreFrameCloseCoordinates z) / W n -
        τ * crossoverStationaryQuarticMean k q₀|}) atTop (𝓝 0) := by
  have ht := tendsto_crossoverNormalizedQuadraticReadoutLaw_quartic_centered_zero q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hWinf hτ hRatio k hFin (half_pos hε)
  have hc := tendsto_crossoverUnrestrictedQuarticMean_div_width q W hq₀ hδ hδ' hq hBulk hQL l hL hRatio k
  let m (n : ℕ) := crossoverUnrestrictedQuarticMean k (l n + 1) (q n)
  let b := τ * crossoverStationaryQuarticMean k q₀
  have hd : Tendsto (fun n ↦ |m n / W n - b|) atTop (𝓝 0) := by
    have h := (hc.sub_const b).abs
    rwa [sub_self, abs_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hd.eventually_le_const (half_pos hε)] with n hn
  apply measure_mono
  intro z hz
  let a := crossoverCyclicFrameTaylorCoefficient (q n) 4
    (Real.sqrt (W n) • ginibreFrameCloseCoordinates z)
  change ε < |a / W n - b| at hz
  change ε / 2 < |(a - m n) / W n|
  by_contra! hb
  have he : |a / W n - b| ≤ |(a - m n) / W n| + |m n / W n - b| := by
    rw [show a / W n - b = (a - m n) / W n + (m n / W n - b) by ring]
    exact abs_add_le _ _
  exact (not_lt_of_ge (he.trans ((add_le_add hb hn).trans_eq (by ring)))) hz

end NHBandPoisson
