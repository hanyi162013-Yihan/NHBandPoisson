module

public import CrossoverArcWindowMassLimit
public import NHBandPoisson.CrossoverArcSpatialRotation

/-! The physical window limits transfer to moving arc positions,
including wrapped intervals, with the same uniform profile bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_lintegral_crossoverArcRotatedIntervalWindowCount
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (s : ∀ n,Fin (l n+1)) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) {D : Set ℂ} (hD : IsCompact D) :
    Tendsto (fun n ↦ ∫⁻ X : BandMatrix (1+k n) (l n+1),
      (crossoverArcWindowEquationCount (crossoverArcRotateSet (s n) (crossoverArcDiscreteInterval (l n) d))
        X (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) D:ℝ≥0∞)
        ∂matrixLaw (1+k n) (l n+1)) atTop
      (𝓝 (ENNReal.ofReal ((d:ℝ)*(volume D).toReal/Real.pi))) := by
  have h := tendsto_lintegral_crossoverArcIntervalWindowCount hτ l k hl hk hLen hRatio d
    (fun n i ↦ a n (i+s n)) hB (fun n i ↦ ha n (i+s n)) hD
  exact h.congr fun n ↦ (lintegral_crossoverArcRotatedWindowCount_eq (s n)
    (crossoverArcDiscreteInterval (l n) d) (a n) _ hD (fun t ↦ (t:ℝ≥0∞))).symm

theorem eventually_crossoverArcRotatedIntervalWindowFactorial_le_shortArc
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (s : ∀ n,Fin (l n+1)) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) {D : Set ℂ} (hD : IsCompact D)
    (hVol : 0<(volume D).toReal) {δ : ℝ} (hδ : 0<δ) (hDiam : ∀ u∈D,∀ v∈D,‖v-u‖≤δ) :
    ∀ η>0,∀ᶠ n in atTop,
      let N (X : BandMatrix (1+k n) (l n+1)) := crossoverArcWindowEquationCount
        (crossoverArcRotateSet (s n) (crossoverArcDiscreteInterval (l n) d))
        X (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) D
      (∫⁻ X,((N X*(N X-1):ℕ):ℝ≥0∞) ∂matrixLaw (1+k n) (l n+1)) ≤
        ENNReal.ofReal ((2*(volume D).toReal*δ^2/(Real.pi*Real.log 2))*d*(d+(3*τ/2)*d^2/6)+η) := by
  intro η hη
  filter_upwards [eventually_crossoverArcIntervalWindowFactorial_le_shortArc_unconditional
    hτ l k hl hk hLen hRatio d hd (fun n i ↦ a n (i+s n)) hB
    (fun n i ↦ ha n (i+s n)) hD hVol hδ hDiam η hη] with n hn
  have h := lintegral_crossoverArcRotatedWindowCount_eq (W:=1+k n) (s n) (crossoverArcDiscreteInterval (l n) d)
    (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) hD (fun t ↦ ((t*(t-1):ℕ):ℝ≥0∞))
  dsimp only at hn ⊢
  exact h.trans_le hn

end NHBandPoisson
