module

public import NHBandPoisson.PinnedRingGibbsCriticalBridge

/-! The ring Gibbs law with the nonlinear energy and constant prefactor
has the Gaussian bridge limit even when length is comparable to width. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem pureRingGibbsWeight_lintegral_ne_top (k : ℕ) {q W : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hW : 0 < W) :
    (∫⁻ y, gibbsWeight q W (fun _ ↦ 0) y ∂pinnedIncrementMeasure k) ≠ ∞ :=
  gibbsWeight_lintegral_ne_top k hq hq' hW.le (show (0 : ℝ) < W / 2 by positivity)
    measurable_const (fun _ _ ↦ by simp)

def pureRingGibbsProbabilityLaw (k : ℕ) {q W : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hW : 0 < W) :
    ProbabilityMeasure (RingIncrements (k + 1)) :=
  pinnedRingGibbsProbabilityLaw k q W (fun _ ↦ 0) (pureRingGibbsWeight_lintegral_ne_top k hq hq' hW)

theorem exists_tvDist_pureRingGibbsProbabilityLaw_clippedEnergy_le {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ D > (0 : ℝ), ∀ {q W u : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1 - δ) (hW : 0 < W) (_hu : 0 < u)
      (k : ℕ), 2 ≤ k + 1 →
      let r := gibbsIncrementRadius δ W 0 u
      let T := Real.sqrt W * r
      let E := 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-u)
      2 * r ≤ 1 → 4 * D * T ^ 3 / W ≤ 1 →
      tvDist (pureRingGibbsProbabilityLaw k hq (hBulk.trans (sub_le_self 1 hδ.le)) hW :
        Measure (RingIncrements (k + 1)))
          ((quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1))).tilted
            (ringClippedEnergyOnIncrements q W T)) ≤
        2 * (E + Real.exp (4 * D * (((k + 1 : ℕ) : ℝ) / W)) * Real.sqrt E) := by
  obtain ⟨D, hD, h⟩ := exists_tvDist_pinnedRingGibbsProbabilityLaw_energyOnlyClip_le hδ hδ'
  refine ⟨D, hD, ?_⟩
  intro q W u hq hBulk hW hu k hk r T E hr hSmall
  have hq' : q ≤ 1 := hBulk.trans (sub_le_self 1 hδ.le)
  have he := h (L := 0) hq hBulk hW hu le_rfl (by positivity) k hk (fun _ ↦ 0)
    measurable_const (fun _ _ ↦ by simp) (pureRingGibbsWeight_lintegral_ne_top k hq hq' hW) hr hSmall
  simpa only [pureRingGibbsProbabilityLaw, T, r, E, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, Real.exp_zero, sub_self,
    Real.sqrt_zero, add_zero] using he

theorem tendsto_pureRingGibbsInterpolatedPathLaw_of_boundedWidth
    (q : ℕ → ℝ) {q₀ δ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWidth : Tendsto W atTop atTop)
    {A : ℝ} (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A) :
    Tendsto (fun n ↦ (pureRingGibbsProbabilityLaw (k n) (hq n)
        ((hBulk n).trans (sub_le_self 1 hδ.le)) (hW n)).map
        (ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ))))) atTop
      (𝓝 (quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀')) := by
  have hq' (n : ℕ) : q n ≤ 1 := (hBulk n).trans (sub_le_self 1 hδ.le)
  exact tendsto_pinnedRingGibbsInterpolatedPathLaw_of_boundedWidth_smallPrefactor
    q hq₀ hq₀' hδ hδ' hq hBulk hQL k hk hK W (fun _ ↦ 0) hW hWidth (fun _ ↦ le_rfl)
    (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ _ ↦ by simp)
    (fun n ↦ pureRingGibbsWeight_lintegral_ne_top (k n) (hq n) (hq' n) (hW n)) hScale
    (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)))

end NHBandPoisson
