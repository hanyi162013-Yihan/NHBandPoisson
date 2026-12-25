module

public import NHBandPoisson.KernelMultinomialLower

/-! A boundary row whose fixed cut flux differs from the flat value
pays a quadratic Stirling loss in its count deviations. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem growingDensityMultinomial_quadratic_lower (A : ℕ) (B : Fin 3 → ℕ)
    (hA : 0<A) (hB : ∑ j,B j=A) (hPos : ∀ j, 0<B j) :
    Real.exp (-(3/(A:ℝ))*∑ j, ((B j:ℝ)-(A:ℝ)/3)^2-3)/((A:ℝ)+1)^3 ≤
      kernelMultinomialWeight A B := by
  let E := Real.exp 1
  let x : ℝ := A
  let s (j : Fin 3) : ℝ := B j
  let z (j : Fin 3) := 3*s j/x
  let d := ∑ j, (s j-x/3)^2
  let P := ∏ j, (s j/E)^(B j)
  let T := E^3*(x+1)^3*P
  have hx : 0<x := by unfold x; exact_mod_cast hA
  have hs (j : Fin 3) : 0<s j := by unfold s; exact_mod_cast hPos j
  have hz (j : Fin 3) : 0<z j := div_pos (mul_pos (by norm_num) (hs j)) hx
  have hE : 0<E := Real.exp_pos _
  have hS : ∑ j,s j=x := by unfold s x; exact_mod_cast hB
  have hFact : (∏ j, ((B j).factorial:ℝ)) ≤ T := by
    calc
      _ ≤ ∏ j, E*(x+1)*(s j/E)^(B j) := by
        apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        intro j _
        have h : B j≤A := by
          rw [← hB]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hj : s j≤x := by unfold s x; exact_mod_cast h
        exact (factorial_le_expBase (B j)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hj le_rfl) hE.le) (by positivity))
      _ = T := by
        unfold T P
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  have hStirling : (1/3:ℝ)^A*((x/E)^A/T) ≤ kernelMultinomialWeight A B := by
    unfold kernelMultinomialWeight
    rw [Nat.cast_prod]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) (factorial_ge_expBase A)
        (Finset.prod_pos fun _ _ ↦ by positivity) hFact) (by positivity)
  have hBase (j : Fin 3) : Real.exp (1-z j) ≤ (x/3)/s j := by
    have h : z j≤Real.exp (z j-1) := by linarith only [Real.add_one_le_exp (z j-1)]
    calc
      _ = (Real.exp (z j-1))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      _ ≤ (z j)⁻¹ := inv_anti₀ (hz j) h
      _ = _ := by unfold z; field_simp [hx.ne', (hs j).ne']
  have hExponent : (∑ j,s j*(1-z j))=-(3/x)*d := by
    have hTerm (j : Fin 3) :
        s j*(1-z j)=-(3/x)*(s j-x/3)^2+(x/3-s j) := by
      unfold z
      field_simp [hx.ne']
      ring
    simp_rw [hTerm,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hS]
    simp [d]
    ring
  have hRatio : Real.exp (-(3/x)*d) ≤ ∏ j, ((x/3)/s j)^(B j) := by
    rw [← hExponent,Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _)
    intro j _
    change Real.exp (((B j:ℕ):ℝ)*(1-z j))≤_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (hBase j) _
  have hNum : (1/3:ℝ)^A*(x/E)^A = ∏ j, ((x/3)/E)^(B j) := by
    rw [← mul_pow,Finset.prod_pow_eq_pow_sum,hB]
    congr 1
    ring
  have hDiv : (∏ j, ((x/3)/s j)^(B j)) = (∏ j, ((x/3)/E)^(B j))/P := by
    unfold P
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← div_pow]
    congr 1
    field_simp [hE.ne',(hs j).ne']
  have hExp : Real.exp (-(3/x)*d-3)=Real.exp (-(3/x)*d)/E^3 := by
    unfold E
    rw [Real.exp_sub,← Real.exp_nat_mul]
    norm_num
  change Real.exp (-(3/x)*d-3)/(x+1)^3≤_
  calc
    _ = Real.exp (-(3/x)*d)/(E^3*(x+1)^3) := by rw [hExp,div_div]
    _ ≤ (∏ j, ((x/3)/s j)^(B j))/(E^3*(x+1)^3) :=
      div_le_div_of_nonneg_right hRatio (by positivity)
    _ = (1/3:ℝ)^A*((x/E)^A/T) := by
      rw [hDiv,← hNum,div_div,← mul_div_assoc]
      unfold T
      ac_rfl
    _ ≤ _ := hStirling

theorem growingDensityMultinomial_uniform_deviation_lower (A : ℕ) (B : Fin 3 → ℕ)
    (hA : 0<A) (hB : ∑ j,B j=A) (hPos : ∀ j, 0<B j) (η : ℝ)
    (hClose : ∀ j, |(B j:ℝ)-(A:ℝ)/3|≤η) :
    Real.exp (-(9*η^2/(A:ℝ))-3)/((A:ℝ)+1)^3 ≤ kernelMultinomialWeight A B := by
  refine le_trans ?_ (growingDensityMultinomial_quadratic_lower A B hA hB hPos)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hSum : ∑ j, ((B j:ℝ)-(A:ℝ)/3)^2 ≤ 3*η^2 := by
    calc
      _ = ∑ j, |(B j:ℝ)-(A:ℝ)/3|^2 := by simp only [sq_abs]
      _ ≤ ∑ _j : Fin 3, η^2 := Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hClose j) _
      _ = _ := by simp
  have h := mul_le_mul_of_nonneg_left hSum (show (0:ℝ)≤3/(A:ℝ) by positivity)
  linarith only [h,show 3/(A:ℝ)*(3*η^2)=9*η^2/(A:ℝ) by ring]

end NHBandPoisson
