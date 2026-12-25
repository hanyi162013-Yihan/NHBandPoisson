module

public import NHBandPoisson.RevisedRingRowCost

/-! The rounded comparison row has polynomial cost at central counts.
An arbitrary perturbation of its cells costs at most their quadratic
energy, which is needed when the outside of an interval is fixed. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedRing

variable {W l : ℕ} {q δ : ℝ} {b : Fin 3 → ℕ}

theorem poisson_lower {m : ℕ} {t : ℝ} (ht : 0<t) (hm : m≤W) (hW : 0<W) :
    Real.exp (-(1+Real.log (2*W:ℝ)) - ((m:ℝ)-t)^2/t) ≤ kernelPoissonWeight t m := by
  let L := Real.log (2*(W:ℝ))
  let u := (m:ℝ)/t - 2
  have hb : (m:ℝ)/Real.exp 1 ≤ Real.exp u * t := by
    have h := Real.add_one_le_exp ((m:ℝ)/t-1)
    rw [sub_add_cancel] at h
    rw [show u = (m:ℝ)/t-1-1 by unfold u; ring, Real.exp_sub,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ ht).mp h) (Real.exp_nonneg _)
  have hL : (m:ℝ)+1 ≤ Real.exp L := by
    rw [Real.exp_log (by positivity)]
    exact_mod_cast (show m+1 ≤ 2*W by omega)
  have hF : (m.factorial:ℝ) ≤ Real.exp (1+L+(m:ℝ)*u) * t^m := by
    refine (factorial_le_expBase _).trans ?_
    rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,mul_assoc _ _ (t^m),← mul_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hL (Real.exp_nonneg _))
      (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
  unfold kernelPoissonWeight
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hF (Real.exp_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add]
  have he : -(1+L)-((m:ℝ)-t)^2/t+(1+L+(m:ℝ)*u) = -t := by
    unfold u
    field_simp
    ring
  rw [he]

theorem three_poisson (a : ℕ) (hb : ∑ j, b j = a) :
    (∏ j, kernelPoissonWeight ((a:ℝ)/3) (b j)) =
      kernelPoissonWeight a a * kernelMultinomialWeight a b := by
  unfold kernelPoissonWeight kernelMultinomialWeight
  rw [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,hb,← Real.exp_nat_mul,Nat.cast_prod]
  rw [show ((3:ℕ):ℝ)*(-((a:ℝ)/3)) = -(a:ℝ) by push_cast; ring,
    show (a:ℝ)/3=(a:ℝ)*(1/3) by ring,mul_pow]
  have hprod : 0 < ∏ j, ((b j).factorial:ℝ) := prod_pos fun _ _ ↦ by positivity
  field_simp

theorem multinomial_lower {a : ℕ} (hW : 0<W) (ha : 0<a) (ha' : a≤W) (hb : ∑ j, b j = a) :
    Real.exp (-(3*(1+Real.log (2*W:ℝ))) -
      (∑ j, ((b j:ℝ)-a/3)^2)/((a:ℝ)/3)) ≤ kernelMultinomialWeight a b := by
  have hp : kernelPoissonWeight a a ≤ 1 := by
    simpa using poisson_point hW (Nat.cast_nonneg a) (by exact_mod_cast ha') ha'
  have hprod := prod_le_prod₀ (s:=univ) (fun j _ ↦ Real.exp_nonneg _)
    (fun j _ ↦ poisson_lower (by positivity : 0 < (a:ℝ)/3)
      (((single_le_sum (f:=b) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans_eq hb).trans ha') hW)
  rw [three_poisson a hb, ← Real.exp_sum, sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← sum_div] at hprod
  exact (le_of_eq (by congr 1; ring)).trans (hprod.trans
    (mul_le_of_le_one_left (kernelMultinomialWeight_nonneg _ _) hp))

theorem rowWeight_lower (hW : 0<W) (hlog : 1 ≤ Real.log (2*(W:ℝ))) (hδ : 0<δ)
    (hq' : q ≤ 1-δ) (hl : (l:ℝ) ≤ W*q) (hl' : (W:ℝ)*q ≤ l+1)
    (hb : ∑ j, b j=W-l) :
    Real.exp (-(12*Real.log (2*(W:ℝ))+6/δ*rowCost W q l b)) ≤ rowWeight W q l b := by
  have hw : 0 < (W:ℝ) := by positivity
  have hgap : (l:ℝ) < W := by nlinarith only [hl,mul_le_mul_of_nonneg_left hq' hw.le,mul_pos hw hδ]
  have hlW : l < W := by exact_mod_cast hgap
  let a := W-l
  let L := Real.log (2*(W:ℝ))
  let x := (l:ℝ)-W*q
  let d (j : Fin 3) := (b j:ℝ)-W*(1-q)/3
  let c (j : Fin 3) := (b j:ℝ)-(a:ℝ)/3
  have hP : Real.exp (-2-L) ≤ kernelPoissonWeight (W*q) l := by
    rw [Real.exp_sub]
    exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
      (by rw [Real.exp_log (by positivity)]; exact_mod_cast (show l+1 ≤ 2*W by omega))).trans
        (kernelPoissonWeight_floor_lower _ _ hl hl')
  have hM := multinomial_lower hW (Nat.sub_pos_of_lt hlW) (Nat.sub_le W l) hb
  have hA : (W:ℝ)*δ ≤ (a:ℝ) := by
    unfold a
    rw [Nat.cast_sub hlW.le]
    nlinarith only [hl,hq',hw]
  have hc (j) : c j ^ 2 ≤ 2*d j^2 + 2*x^2/9 := by
    have he : c j = d j + x/3 := by
      unfold d c x a
      rw [Nat.cast_sub hlW.le]
      ring
    rw [he]
    linarith only [sq_nonneg (d j-x/3)]
  have hsum := sum_le_sum (s:=univ) (fun i _ ↦ hc i)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  have hcost : (∑ i,c i^2)/((a:ℝ)/3) ≤ 6/δ*rowCost W q l b := by
    change (∑ i,c i^2)/((a:ℝ)/3) ≤ 6/δ*((x^2+∑ i,d i^2)/W)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (div_le_div_of_nonneg_right hA (by norm_num : (0:ℝ)≤3))).trans ?_
    field_simp
    linarith only [hsum,sq_nonneg x]
  have hP' : 0 ≤ kernelPoissonWeight (W*q) l := (Real.exp_nonneg _).trans hP
  refine le_trans ?_ (mul_le_mul hP hM (Real.exp_nonneg _) hP')
  rw [← Real.exp_add,Real.exp_le_exp]
  change -(12*L+6/δ*rowCost W q l b) ≤ -2-L + (-(3*(1+L)) - (∑ i,c i^2)/((a:ℝ)/3))
  linarith only [hcost,show 1≤L from hlog]

end NHBandPoisson.RevisedRing
