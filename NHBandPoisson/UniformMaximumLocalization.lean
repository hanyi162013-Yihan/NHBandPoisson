module

public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! Uniform convergence confines maximizers near the nonzero part of
a decaying profile and preserves global maximality in the limit. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem eventually_maximizers_in_positive_interval_of_tendstoUniformly
    {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (h : TendstoUniformly F f l) (hC : ContinuousAt f 0)
    (hLeft : ∀ x ≤ (0:ℝ), f x = 0) (hTop : Tendsto f atTop (𝓝 0))
    {x₀ : ℝ} (h₀ : 0 < |f x₀|) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ᶠ n in l, ∀ x : ℝ,
      (∀ y : ℝ, |F n y| ≤ |F n x|) → x ∈ Icc a b := by
  let m := |f x₀|
  have hm : 0 < m := h₀
  have hε : 0 < m/4 := by positivity
  obtain ⟨d,hd,hD⟩ := Metric.continuousAt_iff.mp hC (m/4) hε
  let a := d/2
  have ha : 0 < a := half_pos hd
  have hSmallL (x : ℝ) (hx : x ≤ a) : |f x| < m/4 := by
    rcases le_or_gt x 0 with h | h
    · rw [hLeft x h,abs_zero]
      exact hε
    · have hxd : dist x 0 < d := by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg h.le]
        exact hx.trans_lt (half_lt_self hd)
      have hh := hD hxd
      rwa [Real.dist_eq,hLeft 0 le_rfl,sub_zero] at hh
  have he : ∀ᶠ x in atTop, |f x| < m/4 := by
    simpa only [abs_zero] using hTop.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < m/4 by simpa using hε))
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp he
  let b := max b₀ (a+1)
  have hb : a < b := (lt_add_of_pos_right a zero_lt_one).trans_le (le_max_right _ _)
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp h (m/4) hε] with n hn x hx
  have hU (t : ℝ) : |F n t-f t| < m/4 := by
    simpa only [Real.dist_eq,abs_sub_comm] using hn t
  have hLower : 3*m/4 < |F n x₀| := by
    have h := abs_sub_abs_le_abs_sub (f x₀) (F n x₀)
    rw [abs_sub_comm] at h
    linarith [h.trans_lt (hU x₀)]
  by_contra! hout
  have hSmall : |f x| < m/4 := by
    rcases lt_or_ge x a with h | h
    · exact hSmallL x h.le
    · have hxB : b < x := lt_of_not_ge fun h' ↦ hout ⟨h,h'⟩
      exact hb₀ x ((le_max_left _ _).trans hxB.le)
  have hUpper : |F n x| < m/2 := by
    have h := (abs_sub_abs_le_abs_sub (F n x) (f x)).trans_lt (hU x)
    linarith
  linarith [hx x₀]

theorem limit_is_maximizer_of_tendstoUniformly
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (h : TendstoUniformly F f l) {x : ι → ℝ} {z : ℝ} (hx : Tendsto x l (𝓝 z))
    (hC : ContinuousAt f z) (hMax : ∀ᶠ n in l, ∀ y : ℝ, |F n y| ≤ |F n (x n)|) :
    ∀ y : ℝ, |f y| ≤ |f z| := by
  have hDiag : Tendsto (fun n ↦ F n (x n)) l (𝓝 (f z)) := by
    have hErr : Tendsto (fun n ↦ F n (x n)-f (x n)) l (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn
      simpa only [Real.dist_eq,sub_zero,abs_sub_comm] using hn (x n)
    have h := hErr.add (hC.tendsto.comp hx)
    simpa only [sub_add_cancel,zero_add,Function.comp_def] using h
  intro y
  exact le_of_tendsto_of_tendsto ((h.tendsto_at y).abs) hDiag.abs
    (hMax.mono fun n hm ↦ hm y)

end NHBandPoisson
