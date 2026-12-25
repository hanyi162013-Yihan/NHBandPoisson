module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Fifth-order estimates for the scalar logarithm and inverse
in the small complex deviation from the flat angular factor. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverScalarDeviationQuartic (q : ℝ) (z : ℂ) : ℂ :=
  (1-(q:ℂ))*z+((q:ℂ)-1/2)*z^2+(1/3-(q:ℂ))*z^3+((q:ℂ)-1/4)*z^4

theorem norm_crossoverScalarDeviationQuartic_error_le {q : ℝ} (hq : 0≤q) (hq₁ : q≤1)
    {z : ℂ} (hz : ‖z‖≤1/2) :
    ‖Complex.log (1+z)+(q:ℂ)*((1+z)⁻¹-1)-crossoverScalarDeviationQuartic q z‖≤3*‖z‖^5 := by
  have hz' : ‖z‖<1 := hz.trans_lt (by norm_num)
  have hZ : 1-‖z‖≤‖1+z‖ := by
    have h := norm_add_le (1+z:ℂ) (-z)
    rw [add_neg_cancel_right,norm_one,norm_neg] at h
    linarith only [h]
  have hI : ‖(1+z)⁻¹‖≤2 := by
    rw [norm_inv,inv_eq_one_div]
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ)<1/2)
      (by linarith only [hz,hZ])).trans_eq (by norm_num)
  have hZ₀ : (1+z:ℂ)≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (by linarith only [hz,hZ]))
  have hInv : (1+z)⁻¹-1-(-z+z^2-z^3+z^4) = -(1+z)⁻¹*z^5 := by
    field_simp
    ring
  have hLog : Complex.logTaylor 5 z=z-z^2/2+z^3/3-z^4/4 := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]
    ring
  have h₁ := Complex.norm_log_sub_logTaylor_le 4 hz'
  rw [hLog] at h₁
  have h₁' : ‖Complex.log (1+z)-(z-z^2/2+z^3/3-z^4/4)‖ ≤ ‖z‖^5 := by
    refine h₁.trans ?_
    have h := inv_le_inv₀ (by linarith only [hz] : (0:ℝ)<1-‖z‖) (by norm_num : (0:ℝ)<1/2)
    have hInv' : (1-‖z‖)⁻¹ ≤ 2 := by
      exact (h.mpr (by linarith only [hz])).trans_eq (by norm_num)
    have hMul := mul_le_mul_of_nonneg_left hInv' (pow_nonneg (norm_nonneg z) 5)
    norm_num at *
    linarith only [hMul,pow_nonneg (norm_nonneg z) 5]
  have h₂ : ‖(q:ℂ)*((1+z)⁻¹-1-(-z+z^2-z^3+z^4))‖≤2*‖z‖^5 := by
    rw [hInv,norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg hq]
    exact (mul_le_mul hq₁ (mul_le_mul_of_nonneg_right hI (by positivity)) (by positivity) zero_le_one).trans_eq
      (one_mul _)
  let U := Complex.log (1+z)-(z-z^2/2+z^3/3-z^4/4)
  let V := (q:ℂ)*((1+z)⁻¹-1-(-z+z^2-z^3+z^4))
  have he : Complex.log (1+z)+(q:ℂ)*((1+z)⁻¹-1)-crossoverScalarDeviationQuartic q z=U+V := by
    unfold U V crossoverScalarDeviationQuartic
    ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h₁' h₂).trans_eq (by ring))

theorem norm_crossoverPow_sub_pow_le {x y : ℂ} {r : ℝ}
    (hr : 0≤r) (hx : ‖x‖≤r) (hy : ‖y‖≤r) (k : ℕ) :
    ‖x^(k+1)-y^(k+1)‖≤((k+1:ℕ):ℝ)*r^k*‖x-y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : x^(k+1+1)-y^(k+1+1) =
        x^(k+1)*(x-y)+(x^(k+1)-y^(k+1))*y := by
      rw [pow_succ x,pow_succ y]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_pow]
    refine (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _))
      (mul_le_mul ih hy (norm_nonneg _) (by positivity))).trans_eq ?_
    push_cast
    rw [pow_succ r]
    ring

theorem norm_crossoverScalarDeviationQuartic_sub_le {q : ℝ} (hq : 0≤q) (hq₁ : q≤1)
    {x y : ℂ} (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    ‖crossoverScalarDeviationQuartic q x-crossoverScalarDeviationQuartic q y‖≤10*‖x-y‖ := by
  have hQ (c : ℝ) (hc : 0≤c) (hc₁ : c≤1) : ‖(q:ℂ)-(c:ℂ)‖≤1 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;> linarith only [hq,hq₁,hc,hc₁])
  have h₁ : ‖1-(q:ℂ)‖≤1 := by
    rw [norm_sub_rev]
    exact_mod_cast hQ 1 zero_le_one le_rfl
  have h₂ : ‖(q:ℂ)-1/2‖≤1 := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using hQ (1/2) (by norm_num) (by norm_num)
  have h₃ : ‖1/3-(q:ℂ)‖≤1 := by
    rw [norm_sub_rev]
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using hQ (1/3) (by norm_num) (by norm_num)
  have h₄ : ‖(q:ℂ)-1/4‖≤1 := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using hQ (1/4) (by norm_num) (by norm_num)
  let u := (1-(q:ℂ))*(x-y)
  let v := ((q:ℂ)-1/2)*(x^2-y^2)
  let w := (1/3-(q:ℂ))*(x^3-y^3)
  let t := ((q:ℂ)-1/4)*(x^4-y^4)
  have hTerm (c : ℂ) (hc : ‖c‖≤1) (k : ℕ) :
      ‖c*(x^(k+1)-y^(k+1))‖≤((k+1:ℕ):ℝ)*‖x-y‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (by
      simpa only [one_pow,mul_one] using norm_crossoverPow_sub_pow_le zero_le_one hx hy k)
  have he : crossoverScalarDeviationQuartic q x-crossoverScalarDeviationQuartic q y=u+v+w+t := by
    unfold crossoverScalarDeviationQuartic u v w t
    ring
  rw [he]
  calc
    _ ≤ ‖u+v+w‖+‖t‖ := norm_add_le _ _
    _ ≤ ‖u+v‖+‖w‖+‖t‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖u‖+‖v‖+‖w‖+‖t‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ (1+2+3+4:ℝ)*‖x-y‖ := by
      have hu : ‖u‖≤1*‖x-y‖ := by simpa only [u,Nat.zero_add,pow_one,Nat.cast_one] using hTerm _ h₁ 0
      have hv : ‖v‖≤2*‖x-y‖ := hTerm _ h₂ 1
      have hw : ‖w‖≤3*‖x-y‖ := hTerm _ h₃ 2
      have ht : ‖t‖≤4*‖x-y‖ := hTerm _ h₄ 3
      linarith only [hu,hv,hw,ht]
    _ = _ := by norm_num

end NHBandPoisson
