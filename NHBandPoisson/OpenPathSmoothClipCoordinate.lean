module

public import NHBandPoisson.OpenPathClippedSignedLogError
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A continuously differentiable odd clipping map equals the identity
on the central interval and is constant beyond twice its radius. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

def positivePartSquare (x : ℝ) : ℝ := (max x 0) ^ 2

private theorem hasDerivAt_positivePartSquare (x : ℝ) :
    HasDerivAt positivePartSquare (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [positivePartSquare, max_eq_right (mem_Iio.mp hy).le]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ ↦ max t 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hC : Continuous (fun t : ℝ ↦ max t 0) := continuous_id.max continuous_const
      have h : Tendsto (fun t : ℝ ↦ max t 0) (𝓝[≠] (0 : ℝ)) (𝓝 (max 0 0)) :=
        (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [max_self] using h
    refine h.congr' (Eventually.of_forall fun t ↦ ?_)
    simp only [zero_add, positivePartSquare, max_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      sub_zero, smul_eq_mul]
    by_cases ht : 0 < t
    · rw [max_eq_left ht.le, pow_two, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    · rw [max_eq_right (le_of_not_gt ht), zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  · rw [max_eq_left hx.le]
    apply (by simpa [id, Pi.pow_apply] using (hasDerivAt_id' x).fun_pow 2 :
      HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [positivePartSquare, max_eq_left (mem_Ioi.mp hy).le]

private theorem contDiff_positivePartSquare : ContDiff ℝ 1 positivePartSquare := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_positivePartSquare x).differentiableAt, ?_⟩
  rw [show deriv positivePartSquare = (fun x ↦ 2 * max x 0) from
    funext fun x ↦ (hasDerivAt_positivePartSquare x).deriv]
  fun_prop

def openPathSmoothClipCoordinate (T x : ℝ) : ℝ :=
  x - (positivePartSquare (x - T) - positivePartSquare (x - 2 * T)) / (2 * T) +
    (positivePartSquare (-x - T) - positivePartSquare (-x - 2 * T)) / (2 * T)

theorem contDiff_openPathSmoothClipCoordinate (T : ℝ) : ContDiff ℝ 1 (openPathSmoothClipCoordinate T) := by
  unfold openPathSmoothClipCoordinate
  have h := contDiff_positivePartSquare
  fun_prop (disch := assumption)

theorem openPathSmoothClipCoordinate_neg (T x : ℝ) :
    openPathSmoothClipCoordinate T (-x) = -openPathSmoothClipCoordinate T x := by
  unfold openPathSmoothClipCoordinate
  rw [neg_neg]
  ring

theorem openPathSmoothClipCoordinate_eq {T x : ℝ} (hx : |x| ≤ T) :
    openPathSmoothClipCoordinate T x = x := by
  have hT : 0 ≤ T := (abs_nonneg _).trans hx
  have h := abs_le.mp hx
  have h₁ : x - T ≤ 0 := sub_nonpos.mpr h.2
  have h₂ : x - 2 * T ≤ 0 := by linarith only [hT, h₁]
  have h₃ : -x - T ≤ 0 := by linarith only [h.1]
  have h₄ : -x - 2 * T ≤ 0 := by linarith only [hT, h₃]
  simp [openPathSmoothClipCoordinate, positivePartSquare, max_eq_right h₁, max_eq_right h₂,
    max_eq_right h₃, max_eq_right h₄]

private theorem openPathSmoothClipCoordinate_bounds_of_nonneg {T x : ℝ} (hT : 0 < T) (hx : 0 ≤ x) :
    0 ≤ openPathSmoothClipCoordinate T x ∧ openPathSmoothClipCoordinate T x ≤ x ∧
      openPathSmoothClipCoordinate T x ≤ 2 * T := by
  have hn₁ : -x - T ≤ 0 := by linarith only [hT, hx]
  have hn₂ : -x - 2 * T ≤ 0 := by linarith only [hT, hx]
  simp only [openPathSmoothClipCoordinate, positivePartSquare, max_eq_right hn₁, max_eq_right hn₂,
    zero_pow (by decide : (2 : ℕ) ≠ 0), sub_self, zero_div, add_zero]
  rcases le_total x T with h | h
  · have h₂ : x ≤ 2 * T := by linarith only [h, hT]
    simp only [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h₂),
      zero_pow (by decide : (2 : ℕ) ≠ 0), sub_self, zero_div, sub_zero]
    exact ⟨hx, le_rfl, h₂⟩
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases le_total x (2 * T) with h₂ | h₂
  · rw [max_eq_right (sub_nonpos.mpr h₂), zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    have hA : (x - T) ^ 2 / (2 * T) ≤ x - T := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hB := mul_le_mul_of_nonneg_left (show x - T ≤ 2 * T by linarith only [hT, h₂]) (sub_nonneg.mpr h)
      nlinarith only [hB]
    have hB : 0 ≤ (x - T) ^ 2 / (2 * T) := by positivity
    exact ⟨by linarith only [hT, hA], by linarith only [hB], by linarith only [h₂, hB]⟩
  rw [max_eq_left (sub_nonneg.mpr h₂), show x - ((x - T) ^ 2 - (x - 2 * T) ^ 2) / (2 * T) =
    3 * T / 2 by field_simp [hT.ne']; ring]
  exact ⟨by positivity, by linarith only [h₂, hT], by linarith only [hT]⟩

theorem abs_openPathSmoothClipCoordinate_le {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |openPathSmoothClipCoordinate T x| ≤ min |x| (2 * T) := by
  rcases le_total 0 x with hx | hx
  · have h := openPathSmoothClipCoordinate_bounds_of_nonneg hT hx
    rw [abs_of_nonneg hx, abs_of_nonneg h.1]
    exact le_min h.2.1 h.2.2
  · have h := openPathSmoothClipCoordinate_bounds_of_nonneg hT (neg_nonneg.mpr hx)
    rw [← abs_neg (openPathSmoothClipCoordinate T x), ← openPathSmoothClipCoordinate_neg,
      abs_of_nonpos hx, abs_of_nonneg h.1]
    exact le_min h.2.1 h.2.2

theorem abs_sub_openPathSmoothClipCoordinate_le {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |x - openPathSmoothClipCoordinate T x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · have h := openPathSmoothClipCoordinate_bounds_of_nonneg hT hx
    rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr h.2.1)]
    exact sub_le_self _ h.1
  · have h := openPathSmoothClipCoordinate_bounds_of_nonneg hT (neg_nonneg.mpr hx)
    rw [← abs_neg (x - openPathSmoothClipCoordinate T x), neg_sub,
      show openPathSmoothClipCoordinate T x - x = -x - openPathSmoothClipCoordinate T (-x)
        by rw [openPathSmoothClipCoordinate_neg]; ring,
      abs_of_nonneg (sub_nonneg.mpr h.2.1), abs_of_nonpos hx]
    exact sub_le_self _ h.1

private theorem deriv_openPathSmoothClipCoordinate {T : ℝ} (hT : 0 < T) (x : ℝ) :
    deriv (openPathSmoothClipCoordinate T) x =
      1 - ((max (x - T) 0 - max (x - 2 * T) 0) +
        (max (-x - T) 0 - max (-x - 2 * T) 0)) / T := by
  have hPos (s : ℝ) := (hasDerivAt_positivePartSquare (x - s)).comp x ((hasDerivAt_id x).sub_const s)
  have hNeg (s : ℝ) := (hasDerivAt_positivePartSquare (-x - s)).comp x ((hasDerivAt_id x).neg.sub_const s)
  have h := (((hasDerivAt_id x).sub (((hPos T).sub (hPos (2 * T))).div_const (2 * T))).add
    (((hNeg T).sub (hNeg (2 * T))).div_const (2 * T))).deriv
  change deriv (openPathSmoothClipCoordinate T) x = _ at h
  rw [h]
  field_simp [hT.ne']
  ring

theorem abs_deriv_openPathSmoothClipCoordinate_sub_le {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    |deriv (openPathSmoothClipCoordinate T) x - deriv (openPathSmoothClipCoordinate T) y| ≤
      (4 / T) * |x - y| := by
  let g (a u : ℝ) := max (u - a) 0
  let f (u : ℝ) := g T u - g (2 * T) u
  have hg (a u v : ℝ) : |g a u - g a v| ≤ |u - v| := by
    have h := abs_max_sub_max_le_max (u - a) 0 (v - a) 0
    rw [sub_self 0, abs_zero, max_eq_left (abs_nonneg (u - a - (v - a))),
      show u - a - (v - a) = u - v by ring] at h
    exact h
  have hf (u v : ℝ) : |f u - f v| ≤ 2 * |u - v| := by
    unfold f
    rw [show g T u - g (2 * T) u - (g T v - g (2 * T) v) =
      (g T u - g T v) - (g (2 * T) u - g (2 * T) v) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hg T u v) (hg (2 * T) u v)).trans_eq (by ring))
  have he : (1 - (f x + f (-x)) / T) - (1 - (f y + f (-y)) / T) =
      -((f x - f y) + (f (-x) - f (-y))) / T := by ring
  rw [deriv_openPathSmoothClipCoordinate hT, deriv_openPathSmoothClipCoordinate hT]
  change |(1 - (f x + f (-x)) / T) - (1 - (f y + f (-y)) / T)| ≤ _
  rw [he, abs_div, abs_neg, abs_of_pos hT]
  have hn := hf (-x) (-y)
  rw [neg_sub_neg, abs_sub_comm y x] at hn
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hf x y) hn)) hT.le).trans_eq
    (by ring)

theorem deriv_openPathSmoothClipCoordinate_mem_Icc {T : ℝ} (hT : 0 < T) (x : ℝ) :
    deriv (openPathSmoothClipCoordinate T) x ∈ Icc 0 1 := by
  let f (x : ℝ) := max (x - T) 0 - max (x - 2 * T) 0
  have hF₀ (x : ℝ) : 0 ≤ f x := by
    unfold f
    exact sub_nonneg.mpr (max_le_max (by linarith only [hT]) le_rfl)
  have hF (x : ℝ) : f x ≤ T := by
    unfold f
    have h := abs_max_sub_max_le_max (x - T) 0 (x - 2 * T) 0
    rw [sub_self 0, abs_zero, max_eq_left (show 0 ≤ |x - T - (x - 2 * T)| from abs_nonneg _), show x - T - (x - 2 * T) = T by ring,
      abs_of_pos hT] at h
    exact (le_abs_self _).trans h
  have hZero (x : ℝ) (hx : x ≤ 0) : f x = 0 := by
    unfold f
    rw [max_eq_right (by linarith only [hx, hT]), max_eq_right (by linarith only [hx, hT]), sub_self]
  have hSum : f x + f (-x) ≤ T := by
    rcases le_total x 0 with hx | hx
    · rw [hZero x hx, zero_add]
      exact hF _
    · rw [hZero (-x) (neg_nonpos.mpr hx), add_zero]
      exact hF _
  rw [deriv_openPathSmoothClipCoordinate hT]
  change 0 ≤ 1 - (f x + f (-x)) / T ∧ 1 - (f x + f (-x)) / T ≤ 1
  have hUp := (div_le_one hT).mpr hSum
  have hLow := div_nonneg (add_nonneg (hF₀ x) (hF₀ (-x))) hT.le
  exact ⟨sub_nonneg.mpr hUp, sub_le_self _ hLow⟩

theorem abs_deriv_openPathSmoothClipCoordinate_le {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |deriv (openPathSmoothClipCoordinate T) x| ≤ 1 := by
  have h := deriv_openPathSmoothClipCoordinate_mem_Icc hT x
  rw [abs_of_nonneg h.1]
  exact h.2

theorem monotone_openPathSmoothClipCoordinate {T : ℝ} (hT : 0 < T) :
    Monotone (openPathSmoothClipCoordinate T) :=
  monotone_of_deriv_nonneg ((contDiff_openPathSmoothClipCoordinate T).differentiable (by norm_num))
    (fun x ↦ (deriv_openPathSmoothClipCoordinate_mem_Icc hT x).1)

theorem abs_openPathSmoothClipCoordinate_sub_le {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    |openPathSmoothClipCoordinate T x - openPathSmoothClipCoordinate T y| ≤ |x - y| := by
  have h := lipschitzWith_of_nnnorm_deriv_le (C := 1)
    ((contDiff_openPathSmoothClipCoordinate T).differentiable (by norm_num))
    (fun u ↦ by exact_mod_cast (show ‖deriv (openPathSmoothClipCoordinate T) u‖ ≤ 1 by
      rw [Real.norm_eq_abs]; exact abs_deriv_openPathSmoothClipCoordinate_le hT u))
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

theorem openPathClipCoordinate_smoothClip {T : ℝ} (hT : 0 < T) (x : ℝ) :
    openPathClipCoordinate T (openPathSmoothClipCoordinate T x) = openPathClipCoordinate T x := by
  have ht : openPathSmoothClipCoordinate T T = T := openPathSmoothClipCoordinate_eq (by simp [abs_of_nonneg hT.le])
  have ht' : openPathSmoothClipCoordinate T (-T) = -T := by rw [openPathSmoothClipCoordinate_neg, ht]
  rcases le_total x (-T) with hx | hx
  · have h := (monotone_openPathSmoothClipCoordinate hT hx).trans_eq ht'
    simp only [openPathClipCoordinate, min_eq_right (hx.trans (neg_le_self hT.le)),
      min_eq_right (h.trans (neg_le_self hT.le)), max_eq_left hx, max_eq_left h]
  rcases le_total x T with hw | hw
  · rw [openPathSmoothClipCoordinate_eq (abs_le.mpr ⟨hx, hw⟩)]
  · have h := ht.symm.trans_le (monotone_openPathSmoothClipCoordinate hT hw)
    simp only [openPathClipCoordinate, min_eq_left hw, min_eq_left h]

end NHBandPoisson
