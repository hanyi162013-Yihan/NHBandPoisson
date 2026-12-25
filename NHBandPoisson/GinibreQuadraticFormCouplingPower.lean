module

public import NHBandPoisson.GinibreQuadraticFormCoupling
public import Mathlib.Algebra.Order.Chebyshev

/-! An integer power of the Hermitian coupling error is bounded by the
separate powers of the Gaussian error and the two mass discrepancies. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem pow_ginibreQuadraticCoupling_bound {f g d e : ℝ}
    (hg : 0≤g) (hd : 0≤d) (he : 0≤e)
    (h : |f|≤g+(2+(e+d))*(e+d)) (p : ℕ) :
    |f|^(p+1)≤(10:ℝ)^(p+1)*(g^(p+1)+e^(p+1)+d^(p+1)+e^(2*(p+1))+d^(2*(p+1))) := by
  let v : Fin 5→ℝ := ![g,e,d,e^2,d^2]
  have hv : ∀ i,0≤v i := by
    intro i
    fin_cases i <;> simp [v,hg,he,hd]
  have hSum : (∑ i,v i)=g+e+d+e^2+d^2 := by
    simp [v,Fin.sum_univ_succ]
    ring
  have hPow : (∑ i,v i^(p+1))=g^(p+1)+e^(p+1)+d^(p+1)+e^(2*(p+1))+d^(2*(p+1)) := by
    simp only [v,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,pow_mul]
    ring
  have hStep : |f|≤2*∑ i,v i := by
    rw [hSum]
    exact h.trans (by nlinarith [sq_nonneg (e-d)])
  have hJensen := pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=v) (fun i _ ↦ hv i) p
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at hJensen
  have hPowCoeff : (2:ℝ)^(p+1)*5^p≤10^(p+1) := by
    rw [show (10:ℝ)=2*5 by norm_num,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by norm_num)
  calc
    _ ≤ (2*(∑ i,v i))^(p+1) := pow_le_pow_left₀ (abs_nonneg _) hStep _
    _ ≤ (2:ℝ)^(p+1)*(5^p*(∑ i,v i^(p+1))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hJensen (by positivity)
    _ ≤ (10:ℝ)^(p+1)*(∑ i,v i^(p+1)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hPowCoeff (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hv i) _)
    _ = _ := by rw [hPow]

end NHBandPoisson
