module

public import NHBandPoisson.RevisedCoreMoments

/-! The exceptional sets in Section 6.2 may be highly correlated.
Two scalar inequalities absorb the ring cross terms and charge the
exceptional set to the center moments. Outer probabilities suffice. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem revisedCore_absorb {x a b ε : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : ε ≤ 1/3) (h₁ : a ≤ ε * (x+b)) (h₂ : b ≤ ε * (x+a)) : a+b ≤ x := by
  linarith [h₁.trans (mul_le_mul_of_nonneg_right hε (add_nonneg hx hb)),
    h₂.trans (mul_le_mul_of_nonneg_right hε (add_nonneg hx ha))]

/-- The truncation level is ε⁻² since the center moment has order 3/2. -/
theorem revisedCore_tail {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    x ≤ ε * x ^ (3/2 : ℝ) + 1 / ε^2 := by
  rcases le_total x (1/ε^2) with h|h
  · exact h.trans (le_add_of_nonneg_left (by positivity))
  have hs : 1 ≤ ε * Real.sqrt x := by
    have ht := (div_le_iff₀ (by positivity : 0 < ε^2)).mp h
    have he : (ε * Real.sqrt x)^2 = x * ε^2 := by
      rw [mul_pow, Real.sq_sqrt hx, mul_comm]
    nlinarith [show 0 ≤ ε * Real.sqrt x by positivity]
  have he : x ^ (3/2 : ℝ) = x * Real.sqrt x := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),Real.rpow_one,Real.sqrt_eq_rpow]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hs hx,show 0 ≤ (1:ℝ)/ε^2 by positivity]

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 650000 in
/-- A bound on every sample outside one set of outer probability B ε³
gives a bound of order ε on the mean. Only the two local columns need
a moment above one. -/
theorem revisedCore_interpolate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x y u v d : Ω → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t)
    (mx : Measurable x) (my : Measurable y) (mu : Measurable u) (mv : Measurable v)
    {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (ex : (∫⁻ t, ENNReal.ofReal ((x t)^(3/2 : ℝ)) ∂μ) ≤ ENNReal.ofReal revisedCoreMoment)
    (ey : (∫⁻ t, ENNReal.ofReal ((y t)^(3/2 : ℝ)) ∂μ) ≤ ENNReal.ofReal revisedCoreMoment)
    (eu : (∫⁻ t, ENNReal.ofReal (u t) ∂μ) ≤ ENNReal.ofReal A)
    (ev : (∫⁻ t, ENNReal.ofReal (v t) ∂μ) ≤ ENNReal.ofReal A)
    (hd : ∀ t, d t ≤ x t + y t)
    (S : Set Ω) (hS : μ S ≤ ENNReal.ofReal (B * ε^3))
    (hgood : ∀ t ∉ S, d t ≤ ε * (x t + u t + v t)) :
    (∫⁻ t, ENNReal.ofReal (d t) ∂μ) ≤
      ENNReal.ofReal ((1 + 2 * revisedCoreMoment + 2*A + 2*B) * ε) := by
  let X t := ENNReal.ofReal ((x t)^(3/2 : ℝ))
  let Y t := ENNReal.ofReal ((y t)^(3/2 : ℝ))
  let U t := ENNReal.ofReal (u t)
  let V t := ENNReal.ofReal (v t)
  let F t := 1 + (X t + (Y t + (U t + V t)))
  let k := ENNReal.ofReal (2/ε^2)
  have mX : Measurable X := (mx.pow_const _).ennreal_ofReal
  have mY : Measurable Y := (my.pow_const _).ennreal_ofReal
  have mU : Measurable U := mu.ennreal_ofReal
  have mV : Measurable V := mv.ennreal_ofReal
  have mF : Measurable F := measurable_const.add (mX.add (mY.add (mU.add mV)))
  have hM := revisedCoreMoment_pos.le
  have eF : (∫⁻ t, F t ∂μ) ≤ ENNReal.ofReal (1 + 2 * revisedCoreMoment + 2*A) := by
    unfold F
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_add_left mX,lintegral_add_left mY,lintegral_add_left mU]
    refine (add_le_add le_rfl (add_le_add ex (add_le_add ey (add_le_add eu ev)))).trans_eq ?_
    rw [← ENNReal.ofReal_add hA hA,← ENNReal.ofReal_add hM (by positivity),
      ← ENNReal.ofReal_add hM (by positivity),← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    congr 1
    ring
  have hpt (t : Ω) :
      ENNReal.ofReal (d t) ≤ ENNReal.ofReal ε * F t + S.indicator (fun _ ↦ k) t := by
    let r := 1 + ((x t)^(3/2 : ℝ) + ((y t)^(3/2 : ℝ) + (u t + v t)))
    have hx₀ := hx t
    have hy₀ := hy t
    have hu₀ := hu t
    have hv₀ := hv t
    have hr : 0 ≤ r := by unfold r; positivity
    have hr' : ENNReal.ofReal ε * F t = ENNReal.ofReal (ε * r) := by
      unfold F X Y U V r
      rw [ENNReal.ofReal_mul hε.le,ENNReal.ofReal_add (by norm_num) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add hu₀ hv₀,
        ENNReal.ofReal_one]
    rw [hr']
    by_cases h : t ∈ S
    · rw [Set.indicator_of_mem h]
      unfold k
      rw [← ENNReal.ofReal_add (mul_nonneg hε.le hr) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold r
      rw [show 2/ε^2 = 1/ε^2 + 1/ε^2 by ring]
      linarith [hd t,revisedCore_tail hx₀ hε,revisedCore_tail hy₀ hε,
        mul_nonneg hε.le hu₀,mul_nonneg hε.le hv₀]
    · rw [Set.indicator_of_notMem h,add_zero]
      apply ENNReal.ofReal_le_ofReal
      refine (hgood t h).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
      unfold r
      have ht := revisedCore_tail hx₀ zero_lt_one
      norm_num at ht
      linarith [Real.rpow_nonneg hy₀ (3/2 : ℝ)]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (show Measurable (fun t ↦ ENNReal.ofReal ε * F t) from
      measurable_const.mul mF),
    lintegral_const_mul _ mF]
  refine (add_le_add (mul_le_mul_of_nonneg_left eF zero_le)
    ((lintegral_indicator_const_le S k).trans (mul_le_mul_of_nonneg_left hS zero_le))).trans_eq ?_
  unfold k
  rw [← ENNReal.ofReal_mul hε.le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp

/-- The ring, path and difference columns can use different bad sets.
No independence is used when passing from three propagation bounds to one. -/
theorem revisedCore_propagate (μ : Measure Ω) (x a b u v d : Ω → ℝ)
    (hx : ∀ t, 0 ≤ x t) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    {ε B : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/3) (hB : 0 ≤ B)
    (h₁ : μ {t | ε * (x t+b t) < a t} ≤ ENNReal.ofReal (B * ε^3))
    (h₂ : μ {t | ε * (x t+a t) < b t} ≤ ENNReal.ofReal (B * ε^3))
    (h₃ : μ {t | ε * (a t+b t+u t+v t) < d t} ≤ ENNReal.ofReal (B * ε^3)) :
    ∃ S : Set Ω, μ S ≤ ENNReal.ofReal (3*B * ε^3) ∧
      ∀ t ∉ S, d t ≤ ε * (x t + u t + v t) := by
  let S₁ := {t | ε * (x t+b t) < a t}
  let S₂ := {t | ε * (x t+a t) < b t}
  let S₃ := {t | ε * (a t+b t+u t+v t) < d t}
  refine ⟨S₁ ∪ S₂ ∪ S₃,?_,?_⟩
  · refine (measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃ |>.trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro t ht
    have h₁' : a t ≤ ε * (x t+b t) := le_of_not_gt fun h ↦ ht (Or.inl (Or.inl h))
    have h₂' : b t ≤ ε * (x t+a t) := le_of_not_gt fun h ↦ ht (Or.inl (Or.inr h))
    have h₃' : d t ≤ ε * (a t+b t+u t+v t) := le_of_not_gt fun h ↦ ht (Or.inr h)
    exact h₃'.trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
      (revisedCore_absorb (hx t) (ha t) (hb t) hsmall h₁' h₂') _) _) hε.le)

end NHBandPoisson
