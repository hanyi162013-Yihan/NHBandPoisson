module

public import NHBandPoisson.PoissonRatioSharpLowerTailIntegral

/-! The two exterior contributions lose r²/2 in their exponential
rate relative to the middle tilt. Choosing r²/8 for the error in each
moment leaves a positive gap, uniformly over the bulk. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem sharpRatio_exponential_gap {ε r : ℝ} (hε : 0<ε) (hr : 0<r) (D : ℝ) :
    ∀ᶠ τ : ℝ in atTop, ∀ u : ℝ,
      4*Real.exp (u-r^2/4*τ+D) + Real.exp (u-ε/2*τ) < Real.exp (u-D)/2 := by
  have h₁ := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -(r^2/4)<0 by exact neg_neg_of_pos (by positivity)))).const_mul
      (4*Real.exp D)
  have h₂ := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -(ε/2)<0 by exact neg_neg_of_pos (by positivity)))
  have h := h₁.add h₂
  rw [mul_zero,zero_add] at h
  filter_upwards [h.eventually_lt_const (show 0 < Real.exp (-D)/2 by positivity)] with τ ht u
  rw [show u-r^2/4*τ+D = D + -(r^2/4)*τ + u by ring,
    show u-ε/2*τ = -(ε/2)*τ + u by ring, show u-D = -D + u by ring,
    Real.exp_add, Real.exp_add D, Real.exp_add, Real.exp_add]
  change 4*Real.exp D*Real.exp (-(r^2/4)*τ)+Real.exp (-(ε/2)*τ) < Real.exp (-D)/2 at ht
  convert mul_lt_mul_of_pos_right ht (Real.exp_pos u) using 1 <;> ring

private theorem sharpRatio_window_threshold {ε r : ℝ}
    (hε : 0<ε) (hr : 0<r) (hr₁ : r ≤ 1) (hrε : r ≤ ε/8) (D : ℝ) :
    ∀ᶠ τ : ℝ in atTop, ∀ a ≤ (1:ℝ), ∀ P : ℝ,
      Real.exp (((a+r)^2/2-r^2/8)*τ-D)/2 ≤
        4*Real.exp ((((a+r)^2/2-r^2/2+r^2/8)*τ)+D) + P*Real.exp ((a+r)*(a+2*r)*τ) →
      Real.exp (-(a^2/2+ε)*τ) ≤ P := by
  filter_upwards [sharpRatio_exponential_gap hε hr D,eventually_ge_atTop 0] with τ hτ ht a ha P hP
  let u := ((a+r)^2/2-r^2/8)*τ
  have he : -((a^2/2+ε)) + (a+r)*(a+2*r) ≤ ((a+r)^2/2-r^2/8) - ε/2 := by
    nlinarith only [hr,hrε,mul_le_of_le_one_left hr.le ha,mul_le_of_le_one_left hr.le hr₁]
  have he' : Real.exp (-(a^2/2+ε)*τ) * Real.exp ((a+r)*(a+2*r)*τ) ≤ Real.exp (u-ε/2*τ) := by
    rw [← Real.exp_add,Real.exp_le_exp,← add_mul]
    unfold u
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right he ht
  have hu : ((a+r)^2/2-r^2/2+r^2/8)*τ+D = u-r^2/4*τ+D := by unfold u; ring
  rw [hu] at hP
  by_contra! hp
  exact (hτ u).not_ge (hP.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right hp.le (Real.exp_pos _).le).trans he')))

/-- A lower bound in a closed interval of length bτ, for either sign.
The width and distance thresholds work for all 0 ≤ a ≤ A at once. -/
theorem poisson_ratio_sharp_lower_window {δ ε A b : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) (hA : A < 1) (hb : 0 < b) :
    ∃ T > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n,
      let τ := poissonColumnTime i j z
      T ≤ τ → ∀ a ∈ Icc (0:ℝ) A, ∀ s : ℝ, s=1 ∨ s= -1 →
      Real.exp (-(a^2/2+ε)*τ) ≤ (openMatrixLaw W n).real
        {X | s*(openColumnLogRatio i j z X-τ/2) ∈ Icc (a*τ) ((a+b)*τ)} := by
  let r := min (min 1 (ε/8)) (min ((1-A)/2) (b/2))
  have hr : 0<r := by unfold r; have := sub_pos.mpr hA; positivity
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε/8 := (min_le_left _ _).trans (min_le_right _ _)
  have hrA : r ≤ (1-A)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ b/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D,_,hD⟩ := poisson_ratio_sharp_mgf hδ hδ' (r^2/8) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (sharpRatio_window_threshold hε hr hr₁ hrε D)
  refine ⟨max 1 T,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [hD] with W hW n hn hn' z hz i j
  intro τ ht a ha s hs
  have ht₀ : 0 ≤ τ := zero_le_one.trans ((le_max_left _ _).trans ht)
  have har : a+2*r ≤ 1 := by linarith [ha.2]
  have h := sharpRatio_tilted_window_inequality (measurable_openColumnLogRatio i j z)
    (hW n hn hn' z hz i j) hs ha.1 hr har
  refine (hT τ ((le_max_right _ _).trans ht) a (ha.2.trans hA.le) _ h).trans (measureReal_mono ?_)
  intro X hX
  exact ⟨hX.1, hX.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hrb]) ht₀)⟩

end NHBandPoisson
