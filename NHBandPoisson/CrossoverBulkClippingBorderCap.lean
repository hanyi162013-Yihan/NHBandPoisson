module

public import NHBandPoisson.CrossoverBulkMicroscopicSourceBounds
public import NHBandPoisson.CrossoverBulkPhysicalFrameTightness
public import NHBandPoisson.CrossoverSpatialCompactPinComparison

/-! A strict energy sublevel on a bounded frame tube lies in the
strict box and has a common determinant test bound. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "Y[" l "]" => J[l]→G
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "E[" l "]" => (J[l]→M)×(Y[l]×(Fin l→HermitianMatrixCoordinates (k+1)))

set_option maxHeartbeats 3500000 in
theorem exists_eventually_crossoverBulkRawClippingBorderCap_movingOffsets
    {δ τ H : ℝ} (hδ : 0<δ) (hτ : 0<τ) (hH : 0<H)
    (l : ℕ→ℕ) (hl₃ : ∀ᶠ n in atTop,3≤l n+1)
    (a : ℕ→ℂ) (ha : ∀ n,δ≤1-‖a n‖^2) (d : ℕ→F→ℂ) {V₀ : ℝ} (hV₀ : 0≤V₀) (hD : ∀ n,‖d n‖≤V₀)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (Z : ∀ n,Y[l n]→V[l n]) (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    {r s₀ : ℝ} (hs : 0≤s₀) (hr : r≤(s₀/H)^2) :
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d n i
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
    (∀ e>0,∀ᶠ n in atTop,∀ i,‖z n i‖≤1 ∧ ‖z n i-a n‖≤e) →
    ∃ R>0,∀ᶠ n in atTop,∀ (u : G) (p : E[l n]),p∈Cut n u →
      x n p.2.2∉crossoverPhysicalFrameHeightExit H → ∀ s : T,
      W n*ginibreRingPhysicalSchurCost (x n p.2.2) ((σ n:ℂ) • schurFlagUpperOfSpectral (d n) s)<r →
      s∈Metric.closedBall 0 s₀ ∧
        ‖crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n p.2.2)
          (ginibreClosedHeightReadout u (γ n p.2.1)) p.1 (W n)
          (diagonal (d n)) (schurFlagUpperOfSpectral (d n) s)‖≤R := by
  intro σ z x γ Cut hz
  let K := max (max 1 H) ((k+1:ℝ)*max V₀ s₀)
  have hK : 1≤K := (le_max_left 1 H).trans (le_max_left _ _)
  have hHK : H≤K := (le_max_right 1 H).trans (le_max_left _ _)
  have hDK (n : ℕ) : ‖diagonal (d n)‖≤K := by
    rw [l2_opNorm_diagonal]
    exact ((hD n).trans (le_max_left _ _)).trans
      ((le_mul_of_one_le_left (hV₀.trans (le_max_left _ _))
        (by linarith only [Nat.cast_nonneg (α:=ℝ) k])).trans (le_max_right _ _))
  obtain ⟨R,hR,hBound⟩ := exists_eventually_norm_crossoverBulkRetainedBorderDeterminant_le hδ hτ
    hK l hl₃ a ha z hz W hW hRatio Z b hb₀ hb
  refine ⟨R,hR,hBound.mono fun n hn u p hp hHeight s hE ↦ ?_⟩
  have hH' (i : J[l n]) : ‖ginibreFramePhysicalPrefix (x n p.2.2) i‖≤H ∧
        ‖(ginibreFramePhysicalPrefix (x n p.2.2) i)⁻¹‖≤H := by
    have hh := not_lt.mp (fun h ↦ hHeight ⟨i,h⟩)
    exact max_le_iff.mp hh
  have hS := crossoverBulkMicroscopicSchur_energy_lt_imp_mem_ball (x n p.2.2) hH hs
    (fun i ↦ (hH' i).1) (d n) s (hW n) (hE.trans_le hr)
  have hSchur : ‖schurFlagUpperOfSpectral (d n) s‖≤K :=
    ((norm_schurFlagUpperOfSpectral_le k (d n) s).trans
      (mul_le_mul_of_nonneg_left (max_le_max (by simpa only [l2_opNorm_diagonal] using hD n) (mem_closedBall_zero_iff.mp hS))
        (by positivity))).trans (le_max_right _ _)
  exact ⟨hS,hn u p hp (fun i ↦ ⟨(hH' i).1.trans hHK,(hH' i).2.trans hHK⟩) _ _ (hDK n) hSchur⟩

set_option maxHeartbeats 3500000 in
theorem exists_eventually_crossoverBulkRawClippingBorderCap
    {δ τ H : ℝ} (hδ : 0<δ) (hτ : 0<τ) (hH : 0<H)
    (l : ℕ→ℕ) (hl₃ : ∀ᶠ n in atTop,3≤l n+1)
    (a : ℕ→ℂ) (ha : ∀ n,δ≤1-‖a n‖^2) (d : F→ℂ)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (Z : ∀ n,Y[l n]→V[l n]) (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    {r s₀ : ℝ} (hs : 0≤s₀) (hr : r≤(s₀/H)^2) :
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d i
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
    (∀ e>0,∀ᶠ n in atTop,∀ i,‖z n i‖≤1 ∧ ‖z n i-a n‖≤e) →
    ∃ R>0,∀ᶠ n in atTop,∀ (u : G) (p : E[l n]),p∈Cut n u →
      x n p.2.2∉crossoverPhysicalFrameHeightExit H → ∀ s : T,
      W n*ginibreRingPhysicalSchurCost (x n p.2.2) ((σ n:ℂ) • schurFlagUpperOfSpectral d s)<r →
      s∈Metric.closedBall 0 s₀ ∧
        ‖crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n p.2.2)
          (ginibreClosedHeightReadout u (γ n p.2.1)) p.1 (W n)
          (diagonal d) (schurFlagUpperOfSpectral d s)‖≤R :=
  exists_eventually_crossoverBulkRawClippingBorderCap_movingOffsets hδ hτ hH l hl₃ a ha (fun _ ↦ d) (norm_nonneg _) (fun _ ↦ le_rfl)
    W hW hRatio Z b hb₀ hb hs hr

end NHBandPoisson
