module

public import NHBandPoisson.RevisedCoreMeanSharp
public import NHBandPoisson.RevisedCoreMeanCrude
public import NHBandPoisson.RevisedCoreMeanLayer

/-! The minimum of the two evaluation tails has a uniform integrable
majorant at the exponential scale. For very large t the polynomial
loss is absorbed by the extra 1/10 power in the crude estimate. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem revisedCore_combine_mean_tails {u r w A D d b t : ℝ}
    (hw : 0<w) (hr : 0≤r) (hr' : r≤w^2) (hA : 0<A) (hb : 0<b)
    (hd : 0<d) (hd₁ : d≤1/128) (hd₂ : d≤b/48)
    (hu : u = Real.exp (-d*r/w)) (ht : u ≤ t)
    (hD : D*w^19 ≤ Real.exp (b/40*w)) :
    min (4096*(A*Real.exp (-r/(64*w))/t^(3/2:ℝ)+Real.exp (-b*w)))
        (D*w^19/t^(6/5:ℝ)) ≤ 4096*(A+1)*(u/t)^(11/10:ℝ) := by
  have hp : 0<u := by rw [hu]; positivity
  have ht' := hp.trans_le ht
  have ha : 1 ≤ 4096*(A+1) := by linarith
  have hscale : -b*w/40 ≤ (-d*r/w)*(6/5) := by
    have h := mul_le_mul hd₂ hr' hr (by positivity)
    field_simp
    linarith only [h]
  by_cases hx : Real.exp (-b*w/2) ≤ u/t
  · apply (min_le_left _ _).trans
    have h1 : Real.exp (-b*w) ≤ (u/t)^(11/10:ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_nonneg _) hx (by norm_num : (0:ℝ) ≤ 11/10))
      rw [← Real.exp_mul,Real.exp_le_exp]
      linarith only [mul_pos hb hw]
    have h2 : Real.exp (-r/(64*w)) ≤ u^(3/2:ℝ) := by
      rw [hu,← Real.exp_mul,Real.exp_le_exp]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hd₁ hr,hr]
    have h3 : Real.exp (-r/(64*w)) / t^(3/2:ℝ) ≤ (u/t)^(11/10:ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge
        (div_pos hp ht') ((div_le_one ht').mpr ht) (by norm_num : (11/10:ℝ) ≤ 3/2))
      rw [Real.div_rpow hp.le ht'.le]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    rw [mul_div_assoc A]
    linarith only [h1,mul_le_mul_of_nonneg_left h3 hA.le]
  · apply (min_le_right _ _).trans
    have hsmall : (u/t)^(1/10:ℝ) ≤ Real.exp (-b*w/20) := by
      refine (Real.rpow_le_rpow (by positivity) (le_of_not_ge hx) (by norm_num : (0:ℝ)≤1/10)).trans_eq ?_
      rw [← Real.exp_mul]
      congr 1
      ring
    have h1 : (D*w^19)*(u/t)^(1/10:ℝ) ≤ u^(6/5:ℝ) := by
      refine (mul_le_mul hD hsmall (by positivity) (by positivity)).trans ?_
      rw [← Real.exp_add,hu,← Real.exp_mul,Real.exp_le_exp]
      linarith only [hscale]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) ha)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (u/t)^(11/10:ℝ))
    rw [mul_assoc,← Real.rpow_add (div_pos hp ht'),show 1/10+(11/10:ℝ)=6/5 by norm_num,
      Real.div_rpow hp.le ht'.le] at h2
    exact le_of_mul_le_mul_left (by convert h2 using 1; ring) (by positivity : 0 < u^(6/5:ℝ))


end NHBandPoisson

