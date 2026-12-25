module

public import NHBandPoisson.Scores
public import Mathlib.Analysis.Calculus.MeanValue

/-! The local clipping estimate for the interior bonds of an open path. -/

@[expose] public section

namespace NHBandPoisson

private theorem hasDerivAt_bondResponse_exp_other (q s t : ℝ)
    (hs : 0 ≤ s) :
    let D := 1+s+Real.exp t
    HasDerivAt (fun u ↦ bondResponse q s (Real.exp u))
      (-(s*Real.exp t)/D^2 + 6*q*s*Real.exp t/D^3) t := by
  let D (u : ℝ) := 1+s+Real.exp u
  have hd (u : ℝ) : 0 < D u := by dsimp only [D]; positivity
  have hD : HasDerivAt D (Real.exp t) t := (Real.hasDerivAt_exp t).const_add (1+s)
  have h₁ := (hasDerivAt_const t s).div hD (hd t).ne'
  have h₂ := ((hasDerivAt_const t s).div (hD.pow 2) (pow_ne_zero _ (hd t).ne')).const_mul (3*q)
  have h := h₁.sub h₂
  change HasDerivAt (fun u ↦ bondResponse q s (Real.exp u))
    (-(s*Real.exp t)/(D t)^2 + 6*q*s*Real.exp t/(D t)^3) t
  convert h using 1
  · funext u
    change bondResponse q s (Real.exp u) = s / D u - 3*q*(s/(D u)^2)
    change s / D u * (1-3*q/D u) = _
    field_simp [(hd u).ne']
  · rw [show (D ^ 2) t = (D t)^2 from rfl]
    field_simp [(hd t).ne']
    ring

private theorem abs_deriv_bondResponse_exp_other_le (q s t : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hs : 0 ≤ s) :
    |deriv (fun u ↦ bondResponse q s (Real.exp u)) t| ≤ 7 := by
  let r := Real.exp t
  let D := 1+s+r
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hd₁ : 1 ≤ D := by dsimp only [D]; linarith
  have hd : 0 < D := zero_lt_one.trans_le hd₁
  have hD₂ : s*r ≤ D^2 := by
    rw [pow_two]
    exact mul_le_mul (by dsimp only [D]; linarith) (by dsimp only [D]; linarith) hr hd.le
  have hD₃ : D^2 ≤ D^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) hd₁
  have h₁ : s*r/D^2 ≤ 1 := (div_le_one (pow_pos hd _)).mpr hD₂
  have h₂ : 6*q*s*r/D^3 ≤ 6 := by
    apply (div_le_iff₀ (pow_pos hd 3)).mpr
    calc
      _ = 6*(q*(s*r)) := by ring
      _ ≤ 6*(1*(s*r)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hq₁ (mul_nonneg hs hr)) (by norm_num)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hD₂.trans hD₃) (by norm_num)
  rw [(hasDerivAt_bondResponse_exp_other q s t hs).deriv]
  change |-(s*r)/D^2 + 6*q*s*r/D^3| ≤ 7
  refine (abs_add_le _ _).trans ?_
  rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hs hr) (pow_nonneg hd.le _)),
    abs_of_nonneg (by positivity : 0 ≤ 6*q*s*r/D^3)]
  linarith

theorem abs_bondResponse_exp_other_sub_le (q s x y : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hs : 0 ≤ s) :
    |bondResponse q s (Real.exp x) - bondResponse q s (Real.exp y)| ≤ 7*|x-y| := by
  have hf (t : ℝ) : DifferentiableAt ℝ (fun u ↦ bondResponse q s (Real.exp u)) t :=
    (hasDerivAt_bondResponse_exp_other q s t hs).differentiableAt
  have hb (t : ℝ) : ‖deriv (fun u ↦ bondResponse q s (Real.exp u)) t‖ ≤ (7 : ℝ) := by
    simpa only [Real.norm_eq_abs] using abs_deriv_bondResponse_exp_other_le q s t hq₀ hq₁ hs
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (x := y) (y := x) (fun t _ ↦ hf t) (fun t _ ↦ hb t) convex_univ (Set.mem_univ _) (Set.mem_univ _)

private theorem abs_localScore_sub_le (q u v w u' w' : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    |localScore q u v w - localScore q u' v w'| ≤ 7*(|u-u'|+|w-w'|) := by
  let A := bondResponse q (Real.exp v) (Real.exp (-u)) -
    bondResponse q (Real.exp v) (Real.exp (-u'))
  let B := bondResponse q (Real.exp (-v)) (Real.exp w) -
    bondResponse q (Real.exp (-v)) (Real.exp w')
  have he : localScore q u v w - localScore q u' v w' = A-B := by
    unfold localScore A B
    ring
  have ha : |A| ≤ 7*|u-u'| := by
    have h := abs_bondResponse_exp_other_sub_le q (Real.exp v) (-u) (-u') hq₀ hq₁ (Real.exp_nonneg _)
    have he : |(-u)-(-u')| = |u-u'| := by
      rw [show (-u)-(-u') = -(u-u') by ring, abs_neg]
    rw [he] at h
    exact h
  have hb : |B| ≤ 7*|w-w'| := abs_bondResponse_exp_other_sub_le q _ w w' hq₀ hq₁ (Real.exp_nonneg _)
  rw [he]
  linarith [abs_sub A B]

private theorem abs_clip_le (a x : ℝ) (ha : 0 ≤ a) :
    |max (-a) (min a x)| ≤ a := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_sub_clip_eq (a x : ℝ) (ha : 0 ≤ a) :
    |x - max (-a) (min a x)| = max (|x|-a) 0 := by
  by_cases h₁ : a ≤ x
  · rw [min_eq_left h₁, max_eq_right (by linarith : -a ≤ a), abs_of_nonneg (sub_nonneg.mpr h₁),
      abs_of_nonneg (ha.trans h₁), max_eq_left (sub_nonneg.mpr h₁)]
  · have h₁' : x ≤ a := le_of_not_ge h₁
    rw [min_eq_right h₁']
    by_cases h₂ : -a ≤ x
    · rw [max_eq_right h₂, sub_self, abs_zero, max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h₂,h₁'⟩))]
    · have h₂' : x ≤ -a := le_of_not_ge h₂
      have hx : x ≤ 0 := by linarith
      rw [max_eq_left h₂', abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr h₂'),
        max_eq_left (by linarith : 0 ≤ -x-a)]
      ring

/-- The local interior estimate (A.1), with explicit constants valid in
the bulk and with the global bound of log twenty on the middle bond. -/
theorem pathInterior_clipping_bound {δ q u v w : ℝ} (hδ : 0 < δ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1-δ) (hv : |v| ≤ Real.log 20) :
    |v| ≤ max ((1000/δ)*|localScore q u v w|)
      ((14 / (14+δ/1000))*max |u| |w|) := by
  let a := |v|
  let b := max |u| |w|
  let u' := max (-a) (min a u)
  let w' := max (-a) (min a w)
  let g := |localScore q u v w|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
  have hg : 0 ≤ g := abs_nonneg _
  have h₁ := dominant_abs_log_increment_le_of_bounded hδ hq₀ hq₁ hv
    (abs_clip_le a u ha) (abs_clip_le a w ha)
  have h₂ := abs_localScore_sub_le q u' v w' u w hq₀ (by linarith)
  have hu : |u'-u| ≤ max (b-a) 0 := by
    rw [abs_sub_comm]
    exact (abs_sub_clip_eq a u ha).trans_le (max_le_max (sub_le_sub_right (le_max_left _ _) _) le_rfl)
  have hw : |w'-w| ≤ max (b-a) 0 := by
    rw [abs_sub_comm]
    exact (abs_sub_clip_eq a w ha).trans_le (max_le_max (sub_le_sub_right (le_max_right _ _) _) le_rfl)
  have hs : (δ/500)*a ≤ g+14*max (b-a) 0 := by
    have hd := abs_sub_abs_le_abs_sub (localScore q u' v w') (localScore q u v w)
    change (δ/500)*a ≤ |localScore q u' v w'| at h₁
    unfold g
    linarith
  change a ≤ max ((1000/δ)*g) ((14/(14+δ/1000))*b)
  by_cases h : a ≤ (1000/δ)*g
  · exact h.trans (le_max_left _ _)
  · have hsmall : g < δ*a/1000 := by
      have hh : (1000/δ)*g < a := lt_of_not_ge h
      rw [div_mul_eq_mul_div] at hh
      have hh' := (div_lt_iff₀ hδ).mp hh
      linarith
    have hab : a ≤ b := by
      by_contra! hh
      rw [max_eq_right (sub_nonpos.mpr hh.le)] at hs
      nlinarith only [hs,hsmall,mul_nonneg hδ.le ha]
    rw [max_eq_left (sub_nonneg.mpr hab)] at hs
    apply le_trans _ (le_max_right _ _)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < (14 : ℝ)+δ/1000)).mpr
    nlinarith only [hs, hsmall]

end NHBandPoisson
