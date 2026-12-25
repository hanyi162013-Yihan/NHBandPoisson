module

public import NHBandPoisson.CrossoverScalarDeviationQuartic

/-! Substitution of the four homogeneous parts of the exponential
deviation into the scalar logarithm and inverse. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverScalarSeparatedQuartic (q : ℝ) (a b c d : ℂ) : ℂ :=
  (1-(q:ℂ))*(a+b+c+d) + ((q:ℂ)-1/2)*(a^2+2*a*b+b^2+2*a*c) +
    (1/3-(q:ℂ))*(a^3+3*a^2*b) + ((q:ℂ)-1/4)*a^4

private theorem norm_crossoverSeparatedSquare_error_le {a b c d : ℂ} {r : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (ha : ‖a‖≤r) (hb : ‖b‖≤r^2)
    (hc : ‖c‖≤r^3) (hd : ‖d‖≤r^4) :
    ‖(a+b+c+d)^2-(a^2+2*a*b+b^2+2*a*c)‖ ≤ 10*r^5 := by
  have hMul {x y : ℂ} {i j : ℕ} (hx : ‖x‖≤r^i) (hy : ‖y‖≤r^j) (hij : 5 ≤ i + j) :
      ‖x*y‖≤r^5 := by
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) (pow_nonneg hr _)).trans
      ((pow_add r i j).symm.le.trans (pow_le_pow_of_le_one hr hr₁ hij))
  have h_a := hMul (i := 1) (show ‖a‖≤r^1 by simpa) hd (by decide)
  have h_b := hMul hb hc (by decide)
  have h_c := hMul hb hd (by decide)
  have h_d := hMul hc hc (by decide)
  have h_e := hMul hc hd (by decide)
  have h_f := hMul hd hd (by decide)
  let t : Fin 6 → ℂ := ![2*(a*d),2*(b*c),2*(b*d),c*c,2*(c*d),d*d]
  have he : (a+b+c+d)^2-(a^2+2*a*b+b^2+2*a*c)=∑ i, t i := by
    simp only [t,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [t,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,norm_mul (2:ℂ),Complex.norm_ofNat]
  linarith only [h_a,h_b,h_c,h_d,h_e,h_f]

private theorem norm_crossoverSeparatedCube_error_le {a b c d : ℂ} {r : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (ha : ‖a‖≤r) (hb : ‖b‖≤r^2)
    (hc : ‖c‖≤r^3) (hd : ‖d‖≤r^4) :
    ‖(a+b+c+d)^3-(a^3+3*a^2*b)‖ ≤ 60*r^5 := by
  let t := b+c+d
  have hcd : ‖c+d‖≤2*r^3 := by
    exact (norm_add_le _ _).trans ((add_le_add hc (hd.trans
      (pow_le_pow_of_le_one hr hr₁ (by decide : 3≤4)))).trans_eq (two_mul _).symm)
  have ht : ‖t‖≤3*r^2 := by
    have hs : r^3≤r^2 := pow_le_pow_of_le_one hr hr₁ (by decide)
    have h := (norm_add_le b (c+d)).trans
      (add_le_add hb (hcd.trans (mul_le_mul_of_nonneg_left hs (by norm_num))))
    have he : t=b+(c+d) := by unfold t; ring
    rw [he]
    exact h.trans_eq (by ring)
  let U := 3*(a^2*(c+d))
  let V := 3*(a*t^2)
  let W := t^3
  have hU : ‖U‖≤6*r^5 := by
    unfold U
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) hcd (norm_nonneg _) (by positivity))
      (by norm_num)).trans_eq ?_
    ring
  have hV : ‖V‖≤27*r^5 := by
    unfold V
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity) hr)
      (by norm_num)).trans_eq ?_
    ring
  have hW : ‖W‖≤27*r^5 := by
    unfold W
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) ht _).trans ?_
    rw [show (3*r^2)^3=27*r^6 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr₁ (by decide)) (by norm_num)
  rw [show (a+b+c+d)^3-(a^3+3*a^2*b)=U+V+W by unfold U V W t; ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [hU,hV,hW]

private theorem norm_crossoverSeparatedFourth_error_le {a b c d : ℂ} {r : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (ha : ‖a‖≤r) (hb : ‖b‖≤r^2)
    (hc : ‖c‖≤r^3) (hd : ‖d‖≤r^4) :
    ‖(a+b+c+d)^4-a^4‖ ≤ 768*r^5 := by
  let t := b+c+d
  let s := a+b+c+d
  have ht : ‖t‖≤3*r^2 := by
    have h₁ := hc.trans (pow_le_pow_of_le_one hr hr₁ (by decide : 2≤3))
    have h₂ := hd.trans (pow_le_pow_of_le_one hr hr₁ (by decide : 2≤4))
    unfold t
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith only [hb,h₁,h₂]
  have hs : ‖s‖≤4*r := by
    have he : s=a+t := by unfold s t; ring
    rw [he]
    have hSq : r^2≤r := (pow_le_pow_of_le_one hr hr₁ (by decide : 1≤2)).trans_eq (pow_one _)
    refine (norm_add_le _ _).trans ?_
    linarith only [ha,ht,hSq]
  have ha' : ‖a‖≤4*r := ha.trans (by linarith only [hr])
  have h := norm_crossoverPow_sub_pow_le (r := 4*r) (by positivity) hs ha' 3
  have hDiff : s-a=t := by unfold s t; ring
  rw [hDiff] at h
  change ‖s^4-a^4‖≤_
  refine h.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
  push_cast
  ring

theorem norm_crossoverScalarSeparatedQuartic_error_le {q r : ℝ} (hq : 0≤q) (hq₁ : q≤1)
    {a b c d : ℂ} (hr : 0≤r) (hr₁ : r≤1) (ha : ‖a‖≤r) (hb : ‖b‖≤r^2)
    (hc : ‖c‖≤r^3) (hd : ‖d‖≤r^4) :
    ‖crossoverScalarDeviationQuartic q (a+b+c+d)-crossoverScalarSeparatedQuartic q a b c d‖≤
      838*r^5 := by
  have hCoeff (c : ℝ) (hc : c∈Set.Icc (0:ℝ) 1) : ‖(q:ℂ)-(c:ℂ)‖≤1 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;> linarith only [hq,hq₁,hc.1,hc.2])
  have h₁ : ‖(q:ℂ)-1/2‖≤1 := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      using hCoeff (1/2) (by norm_num [Set.mem_Icc])
  have h₂ : ‖1/3-(q:ℂ)‖≤1 := by
    rw [norm_sub_rev]
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      using hCoeff (1/3) (by norm_num [Set.mem_Icc])
  have h₃ : ‖(q:ℂ)-1/4‖≤1 := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      using hCoeff (1/4) (by norm_num [Set.mem_Icc])
  let s := a+b+c+d
  let U := ((q:ℂ)-1/2)*(s^2-(a^2+2*a*b+b^2+2*a*c))
  let V := (1/3-(q:ℂ))*(s^3-(a^3+3*a^2*b))
  let W := ((q:ℂ)-1/4)*(s^4-a^4)
  have hU : ‖U‖≤10*r^5 := by
    unfold U
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
      (norm_crossoverSeparatedSquare_error_le hr hr₁ ha hb hc hd)
  have hV : ‖V‖≤60*r^5 := by
    unfold V
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₂).trans
      (norm_crossoverSeparatedCube_error_le hr hr₁ ha hb hc hd)
  have hW : ‖W‖≤768*r^5 := by
    unfold W
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₃).trans
      (norm_crossoverSeparatedFourth_error_le hr hr₁ ha hb hc hd)
  rw [show crossoverScalarDeviationQuartic q (a+b+c+d)-crossoverScalarSeparatedQuartic q a b c d =
      U+V+W by unfold U V W s crossoverScalarSeparatedQuartic crossoverScalarDeviationQuartic; ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [hU,hV,hW]

end NHBandPoisson
