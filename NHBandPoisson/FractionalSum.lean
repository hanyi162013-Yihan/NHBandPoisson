module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Subadditivity of nonnegative fractional powers. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem real_add_rpow_le_sum {x y p : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0<p) (hp' : p≤1) :
    (x+y)^p≤x^p+y^p := by
  by_cases hz : x+y=0
  · have hX : x=0 := by linarith
    have hY : y=0 := by linarith
    simp [hX,hY,Real.zero_rpow hp.ne']
  let s := x+y
  have hs : 0<s := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hz)
  have hR (u : ℝ) (hu : 0≤u) (hu' : u≤s) : (u/s)≤(u/s)^p := by
    have h := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hu hs.le)
      (div_le_one_of_le₀ hu' hs.le) hp.le hp'
    simpa only [Real.rpow_one] using h
  have hX := hR x hx (le_add_of_nonneg_right hy)
  have hY := hR y hy (le_add_of_nonneg_left hx)
  have H := mul_le_mul_of_nonneg_left (add_le_add hX hY) (Real.rpow_nonneg hs.le p)
  rw [← add_div,show x+y=s from rfl,div_self hs.ne',mul_one,mul_add] at H
  have he (u : ℝ) (hu : 0≤u) : s^p*(u/s)^p=u^p := by
    rw [← Real.mul_rpow hs.le (div_nonneg hu hs.le)]
    congr 1
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ u hs.ne'
  rwa [he x hx,he y hy] at H

theorem real_finset_sum_rpow_le {I : Type*} (s : Finset I) (f : I → ℝ) {p : ℝ}
    (hf : ∀ i∈s, 0≤f i) (hp : 0<p) (hp' : p≤1) :
    (∑ i ∈ s, f i)^p≤∑ i ∈ s, (f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | insert i s hi ih =>
    have hF : ∀ j∈s, 0≤f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (real_add_rpow_le_sum (hf i (Finset.mem_insert_self ..)) (Finset.sum_nonneg hF) hp hp').trans
      (add_le_add_right (ih hF) _)

end NHBandPoisson
