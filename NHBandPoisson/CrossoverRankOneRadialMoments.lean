module

public import NHBandPoisson.UnitExponentialMoments

/-! The two scalar radial moments in Section 16 of the crossover
argument. The polynomial identity is valid also at zero angular factor. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

def crossoverRankOneRadialMoment (n p : ℕ) (W : ℝ) (q T : ℂ) : ℂ :=
  ∫ x : ℝ, (q+T*(x/W:ℝ))^n*(x/W:ℝ)^p ∂expMeasure 1

def crossoverRankOneRadialPolynomial (n : ℕ) (W : ℝ) (q T : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), ((n.factorial:ℂ)/(j.factorial:ℂ))*(T/(W:ℂ))^(n-j)*q^j

def crossoverTruncatedExp (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), z^j/(j.factorial:ℂ)

private theorem integrable_crossover_exp_complex_pow (p : ℕ) :
    Integrable (fun x : ℝ ↦ (x:ℂ)^p) (expMeasure 1) := by
  have h : (fun x : ℝ ↦ (x:ℂ)^p)=fun x ↦ ((x^p:ℝ):ℂ) := by
    funext x
    exact (Complex.ofReal_pow x p).symm
  rw [h]
  exact (integrable_unitExp_pow p).ofReal (𝕜:=ℂ)

private theorem integral_crossover_exp_complex_pow (p : ℕ) :
    ∫ x : ℝ, (x:ℂ)^p ∂expMeasure 1 = (p.factorial:ℂ) := by
  have h : (fun x : ℝ ↦ (x:ℂ)^p)=fun x ↦ ((x^p:ℝ):ℂ) := by
    funext x
    exact (Complex.ofReal_pow x p).symm
  rw [h]
  calc
    _ = ((∫ x : ℝ, x^p ∂expMeasure 1 : ℝ):ℂ) := integral_ofReal
    _ = _ := by rw [integral_unitExp_pow,Complex.ofReal_natCast]

theorem integrable_crossoverRankOneRadialMoment (n p : ℕ) (W : ℝ) (q T : ℂ) :
    Integrable (fun x : ℝ ↦ (q+T*(x/W:ℝ))^n*(x/W:ℝ)^p) (expMeasure 1) := by
  have h (x : ℝ) :
      (q+T*(x/W:ℝ))^n*(x/W:ℝ)^p=
        ∑ j ∈ Finset.range (n+1),
          ((n.choose j:ℂ)*q^j*(T/(W:ℂ))^(n-j)*((W:ℂ)⁻¹)^p)*(x:ℂ)^(n-j+p) := by
    rw [Complex.ofReal_div,show T*((x:ℂ)/(W:ℂ))=(T/(W:ℂ))*(x:ℂ) by ring,add_pow,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_pow,div_eq_mul_inv,pow_add,mul_pow]
    ring
  simp_rw [h]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_crossover_exp_complex_pow _).const_mul _

theorem crossoverRankOneRadialMoment_zero_eq_polynomial (n : ℕ) (W : ℝ) (q T : ℂ) :
    crossoverRankOneRadialMoment n 0 W q T=crossoverRankOneRadialPolynomial n W q T := by
  unfold crossoverRankOneRadialMoment crossoverRankOneRadialPolynomial
  simp only [pow_zero,mul_one]
  have h (x : ℝ) :
      (q+T*(x/W:ℝ))^n=
        ∑ j ∈ Finset.range (n+1), ((n.choose j:ℂ)*q^j*(T/(W:ℂ))^(n-j))*(x:ℂ)^(n-j) := by
    rw [Complex.ofReal_div,show T*((x:ℂ)/(W:ℂ))=(T/(W:ℂ))*(x:ℂ) by ring,add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_pow]
    ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun j _ ↦ (integrable_crossover_exp_complex_pow _).const_mul _)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hc : (n.choose j:ℂ)*((n-j).factorial:ℂ)=(n.factorial:ℂ)/(j.factorial:ℂ) := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).2
    calc
      _ = (n.choose j:ℂ)*(j.factorial:ℂ)*((n-j).factorial:ℂ) := by ring
      _ = _ := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  rw [integral_const_mul,integral_crossover_exp_complex_pow,← hc]
  ring

theorem crossoverRankOneRadialMoment_zero_eq_truncatedExp (n : ℕ) {W : ℝ}
    (hW : W≠0) (q T : ℂ) (hT : T≠0) :
    crossoverRankOneRadialMoment n 0 W q T=
      (n.factorial:ℂ)*(W:ℂ)⁻¹^n*T^n*crossoverTruncatedExp n ((W:ℂ)*q/T) := by
  rw [crossoverRankOneRadialMoment_zero_eq_polynomial]
  unfold crossoverRankOneRadialPolynomial crossoverTruncatedExp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hW' : (W:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hW
  have hPowT : T^n=T^(n-j)*T^j := by rw [← pow_add,Nat.sub_add_cancel hjn]
  have hPowW : ((W:ℂ)⁻¹)^n=((W:ℂ)⁻¹)^(n-j)*((W:ℂ)⁻¹)^j := by
    rw [← pow_add,Nat.sub_add_cancel hjn]
  rw [hPowT,hPowW,div_pow,div_pow,mul_pow,inv_pow,inv_pow]
  field_simp

private theorem crossoverRankOneRadialPolynomial_succ (n : ℕ) (W : ℝ) (q T : ℂ) :
    crossoverRankOneRadialPolynomial (n+1) W q T=
      ((n+1:ℕ):ℂ)*(T/(W:ℂ))*crossoverRankOneRadialPolynomial n W q T+q^(n+1) := by
  unfold crossoverRankOneRadialPolynomial
  rw [Finset.sum_range_succ,Finset.mul_sum]
  have he :
      (((n+1).factorial:ℂ)/((n+1).factorial:ℂ))*(T/(W:ℂ))^(n+1-(n+1))*q^(n+1)=q^(n+1) := by
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),Nat.sub_self,pow_zero,one_mul,one_mul]
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [show n+1-j=(n-j)+1 by omega,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem crossoverRankOneRadialMoment_one_polynomial (n : ℕ) (q T : ℂ) :
    T*crossoverRankOneRadialMoment n 1 (n+1) q T=
      (T-q)*crossoverRankOneRadialMoment n 0 (n+1) q T+q^(n+1) := by
  have hInt : T*crossoverRankOneRadialMoment n 1 (n+1) q T=
      crossoverRankOneRadialMoment (n+1) 0 (n+1) q T-q*crossoverRankOneRadialMoment n 0 (n+1) q T := by
    unfold crossoverRankOneRadialMoment
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub (integrable_crossoverRankOneRadialMoment (n+1) 0 _ _ _)
        ((integrable_crossoverRankOneRadialMoment n 0 _ _ _).const_mul _)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      simp only [pow_zero,mul_one,pow_succ]
      ring
  rw [hInt,crossoverRankOneRadialMoment_zero_eq_polynomial,crossoverRankOneRadialMoment_zero_eq_polynomial,
    crossoverRankOneRadialPolynomial_succ]
  have hW : ((n:ℂ)+1)≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
  push_cast
  field_simp [hW]
  ring

theorem crossoverRankOneRadialMoment_one_eq (n : ℕ) (q T : ℂ) (hT : T≠0) :
    crossoverRankOneRadialMoment n 1 (n+1) q T=
      (1-q/T)*crossoverRankOneRadialMoment n 0 (n+1) q T+(q/T)*q^n := by
  apply (mul_right_inj' hT).1
  rw [crossoverRankOneRadialMoment_one_polynomial,pow_succ]
  field_simp

end NHBandPoisson
