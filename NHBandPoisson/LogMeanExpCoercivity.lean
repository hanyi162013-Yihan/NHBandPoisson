module

public import NHBandPoisson.OpenPathEnergySupportingLine

/-! A uniform quadratic-to-linear lower bound for a log-mean-exponential
with at most three entries and one pinned coordinate. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private theorem log_one_add_ge_fraction {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t) ≤ Real.log (1 + t) := by
  have hp : 0 < 1 + t := by positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have he : 1 - (1 + t)⁻¹ = t / (1 + t) := by
    field_simp
    ring
  linarith only [h, he]

private theorem log_mean_exp_sub_mean_ge_deviation {I : Type*} [Fintype I] [Nonempty I]
    (hI : Fintype.card I ≤ 3) (x : I → ℝ) (j : I) :
    let m := (∑ i, x i) / (Fintype.card I : ℝ)
    let d := x j - m
    0 ≤ d →
      min (d ^ 2) d / 22 ≤ Real.log ((∑ i, Real.exp (x i)) / (Fintype.card I : ℝ)) - m := by
  intro m d hd
  let n : ℝ := Fintype.card I
  let f (i : I) := x i - m
  let Z := ∑ i, Real.exp (f i)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn₃ : n ≤ 3 := by unfold n; exact_mod_cast hI
  have hm : (∑ i, f i) = 0 := by
    unfold f
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ i, x i) - n * ((∑ i, x i) / n) = 0
    field_simp [hn.ne']
    ring
  have hZ : 0 < Z := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hLog : Real.log (Z / n) = Real.log ((∑ i, Real.exp (x i)) / n) - m := by
    have heq : Z / n = ((∑ i, Real.exp (x i)) / n) / Real.exp m := by
      simp only [Z, f, Real.exp_sub, div_eq_mul_inv, ← Finset.sum_mul]
      ring
    rw [heq, Real.log_div (div_pos (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty) hn).ne'
      (Real.exp_ne_zero m), Real.log_exp]
  change min (d ^ 2) d / 22 ≤ Real.log ((∑ i, Real.exp (x i)) / n) - m
  rw [← hLog]
  by_cases hSmall : d ≤ 4
  · let g (i : I) := Real.exp (f i) - (1 + f i)
    have hg (i : I) : 0 ≤ g i := by
      have h := Real.add_one_le_exp (f i)
      unfold g
      linarith only [h]
    have hj : d ^ 2 / 2 ≤ g j := by
      have h := Real.quadratic_le_exp_of_nonneg hd
      change d ^ 2 / 2 ≤ Real.exp d - (1 + d)
      linarith only [h]
    have hsum : (∑ i, g i) = Z - n := by
      unfold g
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hm, add_zero, Z, n]
    have hLower := hj.trans (Finset.single_le_sum (fun i _ ↦ hg i) (Finset.mem_univ j))
    rw [hsum] at hLower
    have hfrac : 1 + d ^ 2 / 6 ≤ Z / n := by
      apply (le_div_iff₀ hn).mpr
      have h := mul_le_mul_of_nonneg_left hn₃ (show 0 ≤ d ^ 2 / 6 by positivity)
      linarith only [h, hLower]
    have hDen : 0 < 6 + d ^ 2 := by positivity
    have hDen' : 6 + d ^ 2 ≤ 22 := by nlinarith only [hSmall, hd]
    calc
      _ ≤ d ^ 2 / 22 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ ≤ d ^ 2 / (6 + d ^ 2) := div_le_div_of_nonneg_left (sq_nonneg _) hDen hDen'
      _ = (d ^ 2 / 6) / (1 + d ^ 2 / 6) := by field_simp
      _ ≤ Real.log (1 + d ^ 2 / 6) := log_one_add_ge_fraction (by positivity)
      _ ≤ _ := Real.log_le_log (by positivity) hfrac
  · have hOne : Real.exp d ≤ Z :=
      Finset.single_le_sum (fun i _ ↦ (Real.exp_pos (f i)).le) (Finset.mem_univ j)
    have hExp : Real.exp d / n ≤ Z / n := div_le_div_of_nonneg_right hOne hn.le
    have hl := Real.log_le_log (div_pos (Real.exp_pos d) hn) hExp
    rw [Real.log_div (Real.exp_ne_zero d) hn.ne', Real.log_exp] at hl
    have hnLog : Real.log n ≤ 2 := (Real.log_le_sub_one_of_pos hn).trans (by linarith only [hn₃])
    refine (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans ?_
    linarith only [hl, hnLog, lt_of_not_ge hSmall]

/-- Any one coordinate is controlled by the log-mean-exponential deficit
when another coordinate is pinned at zero. -/
theorem log_mean_exp_sub_mean_ge_pinned {I : Type*} [Fintype I] [Nonempty I]
    (hI : Fintype.card I ≤ 3) (x : I → ℝ) (i₀ j : I) (h₀ : x i₀ = 0) :
    min (x j ^ 2) |x j| / 198 ≤
      Real.log ((∑ i, Real.exp (x i)) / (Fintype.card I : ℝ)) - (∑ i, x i) / (Fintype.card I : ℝ) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset I) x Finset.univ_nonempty
  let n : ℝ := Fintype.card I
  let m := (∑ i, x i) / n
  let d := x i - m
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn₃ : n ≤ 3 := by unfold n; exact_mod_cast hI
  have hMax (k : I) : x k ≤ x i := hi k (Finset.mem_univ k)
  have hf (k : I) : 0 ≤ x i - x k := sub_nonneg.mpr (hMax k)
  have hsum : (∑ k, (x i - x k)) = n * d := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold d m
    change n * x i - (∑ k, x k) = n * (x i - (∑ k, x k) / n)
    field_simp [hn.ne']
  have hAbs : |x j| ≤ n * d := by
    rw [← hsum]
    by_cases hj : 0 ≤ x j
    · have h := Finset.single_le_sum (fun k _ ↦ hf k) (Finset.mem_univ i₀)
      rw [h₀, sub_zero] at h
      rw [abs_of_nonneg hj]
      exact (hMax j).trans h
    · have hm₀ : 0 ≤ x i := by rw [← h₀]; exact hMax i₀
      have h := Finset.single_le_sum (fun k _ ↦ hf k) (Finset.mem_univ j)
      rw [abs_of_nonpos (le_of_not_ge hj)]
      exact (by linarith only [hm₀] : -x j ≤ x i - x j).trans h
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hAbs) hn
  have hAbs' : |x j| ≤ 3 * d := hAbs.trans (mul_le_mul_of_nonneg_right hn₃ hd)
  have hMin : min (x j ^ 2) |x j| ≤ 9 * min (d ^ 2) d := by
    by_cases hs : d ^ 2 ≤ d
    · rw [min_eq_left hs, ← sq_abs (x j)]
      exact (min_le_left _ _).trans ((pow_le_pow_left₀ (abs_nonneg _) hAbs' 2).trans_eq (by ring))
    · rw [min_eq_right (le_of_not_ge hs)]
      exact (min_le_right _ _).trans (hAbs'.trans (by linarith only [hd]))
  have h := log_mean_exp_sub_mean_ge_deviation hI x i hd
  change min (d ^ 2) d / 22 ≤ _ at h
  exact (show min (x j ^ 2) |x j| / 198 ≤ min (d ^ 2) d / 22 by linarith only [hMin]).trans h

end NHBandPoisson
