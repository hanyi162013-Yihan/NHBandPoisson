module

public import NHBandPoisson.PoissonPrefactorSharpDrift
public import NHBandPoisson.PoissonRatioBranchSlope

/-! Integrate the unscaled drift along the actual displacement of
Section 4.1. This keeps the small factor from the displacement even
on the end layers and for the two-branch mixture. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The same explicit error controls the derivative and finite increment
when the translation is parametrized by the unit interval. -/
theorem probe_mixture_shift_of_drift {r j : Fin (n+1)} {q C ε p : ℝ} {y : Fin n → ℝ}
    (hscale : 0 < probeRatioScale W q)
    (h : ∀ t ∈ Icc (0:ℝ) 1, BranchLogDriftTolerance W r j q C ε
      (y+t • probeRatioShift r j W q p))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v) :
    let τ := (openBlockDistance r j:ℝ)/probeRatioScale W q
    let E := |p| * ε * τ + |p| * C / probeRatioScale W q
    let Φ := fun b (t : ℝ) ↦ growingDensityPinnedBranchPrefactor W r b q
      (y+t • probeRatioShift r j W q p)
    let H := fun t : ℝ ↦ Real.log (u*Φ false t + v*Φ true t)
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt H (deriv H t) t ∧ |deriv H t - p*τ/2| ≤ E) ∧
      |H 1 - H 0 - p*τ/2| ≤ E := by
  intro τ E Φ H
  let s := p / probeRatioScale W q
  let d : ℝ := openBlockDistance r j
  have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt H (deriv H t) t ∧ |deriv H t - p*τ/2| ≤ E := by
    obtain ⟨a,ha,ha'⟩ := h t ht u v hu hv huv
    have hd : HasDerivAt H (s*a) t := probe_branch_line_derivative
      (F:=fun x ↦ Real.log (u*growingDensityPinnedBranchPrefactor W r false q x +
        v*growingDensityPinnedBranchPrefactor W r true q x))
      (w:=probeRatioDirection r j) (y:=y) (s:=s) (t:=t) ha
    rw [hd.deriv]
    refine ⟨hd,?_⟩
    rw [show s*a - p*τ/2 = s*(a-d/2) by unfold s τ d; ring,abs_mul]
    refine (mul_le_mul_of_nonneg_left ha' (abs_nonneg s)).trans_eq ?_
    unfold E s τ
    rw [abs_div,abs_of_pos hscale]
    ring
  refine ⟨hD,?_⟩
  have hc : ContinuousOn H (Icc (0:ℝ) 1) :=
    fun t ht ↦ (hD t ht).1.continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope H (deriv H) zero_lt_one hc
    (fun t ht ↦ (hD t (Ioo_subset_Icc_self ht)).1)
  norm_num only [sub_zero,div_one] at he
  rw [← he]
  exact (hD t (Ioo_subset_Icc_self ht)).2

theorem branchLogDriftTolerance_shift {δ ε : ℝ} (hδ : 0 < δ)
    (h : BranchLogDriftBoundTolerance δ ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
      ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall W r q u y →
      ∀ p : ℝ, |p| ≤ 1 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
      let τ := (openBlockDistance r j:ℝ)/probeRatioScale W q
      let E := |p| * ε * τ + |p| * C / probeRatioScale W q
      let Φ := fun k (t : ℝ) ↦ growingDensityPinnedBranchPrefactor W r k q
        (y+t • probeRatioShift r j W q p)
      let H := fun t : ℝ ↦ Real.log (a*Φ false t + b*Φ true t)
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt H (deriv H t) t ∧ |deriv H t - p*τ/2| ≤ E) ∧
        |H 1 - H 0 - p*τ/2| ≤ E := by
  obtain ⟨C,hC,h⟩ := branchLogDriftTolerance_along_translation hδ h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with W hW hw n hn hn' q hq r j u hu y hy p hp a b ha hb hab
  exact probe_mixture_shift_of_drift
    (probeRatioScale_bounds (by positivity : (0:ℝ) < W) hδ hq).1
    (hW n hn hn' q hq r j u hu y hy p hp) ha hb hab

end NHBandPoisson
