module

public import NHBandPoisson.PoissonDirectionRingNormalizer

/-! Exponential length scales in (C.2). Reducing the allowed exponential
rate for the number of blocks absorbs any fixed power of the dimension.
The increment comparison then requires only a fixed small cube. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson.DirectionRing

theorem long_log_dimension {b : ℝ} (hb : 0 < b) :
    ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ Real.exp (b*W) →
      Real.log ((W*n:ℕ):ℝ) ≤ 2*b*W := by
  have hs := (direction_exp_rate 1 hb 1).eventually_lt_const zero_lt_one
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hs]
    with W hW h n hn hn'
  rw [pow_one,one_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos _),one_mul] at h
  rw [Real.log_le_iff_le_exp (by positivity),Nat.cast_mul,
    show 2*b*W=b*W+b*W by ring,Real.exp_add]
  exact mul_le_mul h.le hn' (by positivity) (by positivity)

/-- Choose b so that a polynomial in Wn times exp(-aW) remains
exponentially small on n ≤ exp(bW). -/
theorem absorb_dimension {a B P : ℝ} (ha : 0 < a) (hB : 0 < B) (hP : 0 ≤ P) :
    ∃ b ∈ Ioc (0:ℝ) a, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ Real.exp (b*W) →
      B*((W*n:ℕ):ℝ)^P * Real.exp (-a*W) ≤ Real.exp (-b*W) := by
  let b := min a (a/(2*P+2))
  have hb : 0 < b := by unfold b; positivity
  have hs := (le_div_iff₀ (by positivity : 0 < 2*P+2)).mp (min_le_right a (a/(2*P+2)))
  refine ⟨b,⟨hb,min_le_left _ _⟩,?_⟩
  filter_upwards [long_log_dimension hb,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (Real.log B/b)]
    with W h hW hB' n hn hn'
  have hg := mul_le_mul_of_nonneg_right (h n hn hn') hP
  rw [Real.rpow_def_of_pos (by positivity : 0 < ((W*n:ℕ):ℝ)),
    ← Real.exp_log hB,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  change b*(2*P+2) ≤ a at hs
  linarith only [hg,(div_le_iff₀ hb).mp hB',
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) W)]

theorem long_cube_radius {δ L P r : ℝ} (hδ : 0 < δ)
    (hP : 0 ≤ P) (hr : 0 < r) :
    ∃ b > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ Real.exp (b*W) →
      gibbsIncrementRadius δ W L ((2*P+6)*Real.log ((W*n:ℕ):ℝ)) ≤ min r 1 := by
  let e := min r 1 * δ / 2000
  have he : 0 < e := by unfold e; positivity
  let b := e^2/(56*(2*P+6))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,?_⟩
  filter_upwards [long_log_dimension hb,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*L/e)]
    with W h hW hw n hn hn'
  have hw' : 0 < (W:ℝ) := by positivity
  have h₁ : 2*L/W ≤ e := (div_le_iff₀ hw').mpr (by linarith only [(div_le_iff₀ he).mp hw])
  have h₂ : Real.sqrt (28*((2*P+6)*Real.log ((W*n:ℕ):ℝ))/W) ≤ e := by
    rw [Real.sqrt_le_iff,div_le_iff₀ hw']
    refine ⟨he.le,?_⟩
    have hf : 56*(2*P+6)*b=e^2 := mul_div_cancel₀ _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (h n hn hn') (by positivity : 0 ≤ 2*P+6),
      congrArg (· * (W:ℝ)) hf]
  rw [gibbsIncrementRadius,div_le_iff₀ hδ]
  unfold e at h₁ h₂
  linarith only [h₁,h₂]

end NHBandPoisson.DirectionRing
