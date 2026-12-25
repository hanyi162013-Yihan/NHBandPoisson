module

public import NHBandPoisson.KernelStirlingBounds
public import NHBandPoisson.KernelMultinomialChernoff

/-! Lower normalization bounds for the balanced reference witness. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem kernelMultinomialWeight_ge_uniform_base (A : ℕ) (B : Fin 3 → ℕ) (hB : ∑ j, B j=A) :
    (1/3 : ℝ)^A ≤ kernelMultinomialWeight A B := by
  rw [kernelMultinomialWeight_eq A B hB]
  apply le_mul_of_one_le_right (by positivity)
  exact_mod_cast (Nat.multinomial_pos Finset.univ B)

private theorem pow_balanced_ratio_ge (A : ℕ) : Real.exp (-6) ≤ ((A : ℝ)/((A : ℝ)+6))^A := by
  by_cases hA : A=0
  · subst A
    simp
  · let x : ℝ := A
    let s : ℝ := 6/x
    have hx : 0 < x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
    have hs : 0 ≤ s := by unfold s; positivity
    have h : (1+s)^A ≤ Real.exp 6 := by
      calc
        _ ≤ (Real.exp s)^A := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp s]) _
        _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 1
          change x*(6/x)=6
          exact mul_div_cancel₀ 6 hx.ne'
    have hQ : x/(x+6) = (1+s)⁻¹ := by
      unfold s
      have hP : 1+6/x ≠ 0 := by positivity
      field_simp [hx.ne',hP]
    rw [show ((A : ℝ)/((A : ℝ)+6))=x/(x+6) from rfl,hQ,inv_pow,Real.exp_neg]
    exact inv_anti₀ (by positivity) h

/-- A row with all cell counts within two above its balanced level has
at least polynomial reference probability. A lower bound on each cell
is unnecessary. -/
theorem kernelMultinomialWeight_nearBalanced_lower (A : ℕ) (B : Fin 3 → ℕ)
    (hB : ∑ j, B j=A) (hclose : ∀ j, (B j : ℝ) ≤ (A : ℝ)/3+2) :
    Real.exp (-9)/((A : ℝ)+1)^3 ≤ kernelMultinomialWeight A B := by
  let E := Real.exp 1
  let x : ℝ := A
  let u := x/3+2
  let D : ℝ := ∏ j : Fin 3, ((B j).factorial : ℝ)
  let T : ℝ := E^3*(x+1)^3*(u/E)^A
  have hE : 0 < E := Real.exp_pos _
  have hx : 0 ≤ x := Nat.cast_nonneg A
  have hu : 0 < u := by unfold u; positivity
  have hD : 0 < D := Finset.prod_pos (fun _ _ ↦ by positivity)
  have hUpper : D ≤ T := by
    unfold D T
    calc
      _ ≤ ∏ j : Fin 3, E*(x+1)*(u/E)^(B j) := by
        apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        intro j _
        have hj : (B j : ℝ) ≤ x := by
          have h := Finset.single_le_sum (f := B) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          rw [hB] at h
          change (B j : ℝ) ≤ (A : ℝ)
          exact_mod_cast h
        refine (factorial_le_expBase (B j)).trans ?_
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (add_le_add hj le_rfl) hE.le
        · exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hclose j) hE.le) _
        · positivity
        · positivity
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum,hB,mul_pow]
  have hLow : (1/3 : ℝ)^A*((x/E)^A/T) ≤ kernelMultinomialWeight A B := by
    unfold kernelMultinomialWeight
    rw [Nat.cast_prod]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (factorial_ge_expBase A) hD hUpper) (by positivity)
  have hQ : (1/3 : ℝ)*(x/E)/(u/E) = x/(x+6) := by
    have hP : x+6 ≠ 0 := by positivity
    unfold u
    field_simp [hE.ne',hP,show x/3+2 ≠ 0 from hu.ne']
    ring
  have hRat : (1/3 : ℝ)^A*((x/E)^A/T) = (x/(x+6))^A/(E^3*(x+1)^3) := by
    unfold T
    calc
      _ = (((1/3 : ℝ)^A*(x/E)^A)/(u/E)^A)/(E^3*(x+1)^3) := by
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      _ = _ := by rw [← mul_pow,← div_pow,hQ]
  have hExp : Real.exp (-6)/E^3 = Real.exp (-9) := by
    unfold E
    rw [← Real.exp_nat_mul,← Real.exp_sub]
    norm_num
  calc
    _ = Real.exp (-6)/(E^3*(x+1)^3) := by rw [div_mul_eq_div_div,hExp]
    _ ≤ (x/(x+6))^A/(E^3*(x+1)^3) := div_le_div_of_nonneg_right (pow_balanced_ratio_ge A) (by positivity)
    _ = (1/3 : ℝ)^A*((x/E)^A/T) := hRat.symm
    _ ≤ _ := hLow

end NHBandPoisson
