module

public import NHBandPoisson.KernelRowChernoff
public import Mathlib.Data.Nat.Choose.Multinomial

/-! Exact multinomial row moments and concentration for a cell count. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

def kernelNominalRows (A : ℕ) : Finset (Fin 3 → ℕ) := Finset.piAntidiag Finset.univ A

theorem mem_kernelNominalRows (A : ℕ) (C : Fin 3 → ℕ) :
    C ∈ kernelNominalRows A ↔ ∑ i, C i=A := by
  simp [kernelNominalRows]

theorem kernelMultinomialWeight_nonneg (A : ℕ) (C : Fin 3 → ℕ) : 0 ≤ kernelMultinomialWeight A C := by
  unfold kernelMultinomialWeight
  positivity

/-- A coordinate of the three-cell multinomial has the exact binomial
exponential moment, calculated from the multinomial expansion. -/
theorem kernelMultinomial_centered_expMoment (A : ℕ) (j : Fin 3) (s : ℝ) :
    (∑ C ∈ kernelNominalRows A, kernelMultinomialWeight A C *
      Real.exp (s*((C j : ℝ)-(A : ℝ)/3))) =
      Real.exp (-s*(A : ℝ)/3)*((Real.exp s+2)/3)^A := by
  let d (i : Fin 3) : ℝ := (1/3) * (if i=j then Real.exp s else 1)
  have hsum : (∑ i, d i) = (Real.exp s+2)/3 := by
    rw [← Finset.sum_erase_add _ d (Finset.mem_univ j)]
    have hT : (∑ i ∈ Finset.univ.erase j, d i) = 2/3 := by
      rw [Finset.sum_congr rfl (fun i hi ↦ show d i = 1/3 by simp [d,(Finset.mem_erase.mp hi).1]),
        Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
      norm_num
    rw [hT]
    simp [d]
    ring
  have hprod (C : Fin 3 → ℕ) (hC : C ∈ kernelNominalRows A) :
      (∏ i, (d i)^(C i)) = (1/3 : ℝ)^A * Real.exp (s*(C j : ℝ)) := by
    have hA := (mem_kernelNominalRows A C).mp hC
    unfold d
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hA]
    congr 1
    rw [Finset.prod_eq_single j]
    · rw [ite_eq_left rfl,mul_comm,Real.exp_nat_mul]
    · intro i _ hi
      simp [hi]
    · simp
  calc
    _ = Real.exp (-s*(A : ℝ)/3) * ∑ C ∈ kernelNominalRows A,
        (Nat.multinomial Finset.univ C : ℝ) * ∏ i, (d i)^(C i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C hC
      rw [hprod C hC,kernelMultinomialWeight_eq _ _ ((mem_kernelNominalRows A C).mp hC),
        mul_sub,Real.exp_sub]
      have he : (Real.exp (s*((A : ℝ)/3)))⁻¹ = Real.exp (-s*(A : ℝ)/3) := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [div_eq_mul_inv (Real.exp (s*(C j : ℝ))) (Real.exp (s*((A : ℝ)/3))),he]
      ring
    _ = _ := by
      unfold kernelNominalRows
      rw [← Finset.sum_pow_eq_sum_piAntidiag Finset.univ d A,hsum]

theorem sum_kernelMultinomialWeight (A : ℕ) :
    ∑ C ∈ kernelNominalRows A, kernelMultinomialWeight A C = 1 := by
  have h := kernelMultinomial_centered_expMoment A 0 0
  norm_num at h
  exact h

theorem kernelMultinomial_centered_expMoment_quadratic (A : ℕ) (W s : ℝ)
    (hW : (A : ℝ) ≤ W) (hs : |s| ≤ 1) (j : Fin 3) :
    (∑ C ∈ kernelNominalRows A, kernelMultinomialWeight A C *
      Real.exp (s*((C j : ℝ)-(A : ℝ)/3))) ≤ Real.exp (W*s^2) := by
  rw [kernelMultinomial_centered_expMoment]
  have hK : (Real.exp s+2)/3 ≤ Real.exp ((Real.exp s-1)/3) := by
    have h := Real.add_one_le_exp ((Real.exp s-1)/3)
    nlinarith only [h]
  calc
    _ ≤ Real.exp (-s*(A : ℝ)/3) * (Real.exp ((Real.exp s-1)/3))^A :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK _) (Real.exp_pos _).le
    _ = Real.exp ((A : ℝ)/3*(Real.exp s-1-s)) := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := (le_abs_self (Real.exp s-1-s)).trans (Real.abs_exp_sub_one_sub_id_le hs)
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) A]) (sq_nonneg s))

theorem kernelMultinomial_scaled_absTail_le (A W : ℕ) (hW : A ≤ W) (ε : ℝ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 2) (j : Fin 3) :
    (∑ C ∈ kernelNominalRows A, if (W : ℝ)*ε < |(C j : ℝ)-(A : ℝ)/3|
        then kernelMultinomialWeight A C else 0) ≤
      2*Real.exp (-(W : ℝ)*ε^2/4) := by
  let s := ε/2
  have hs : 0 ≤ s := by unfold s; positivity
  have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs]; unfold s; linarith
  have hs2 : |-s| ≤ 1 := by simpa using hs1
  have hp := kernelMultinomial_centered_expMoment_quadratic A W s (by exact_mod_cast hW) hs1 j
  have hn := kernelMultinomial_centered_expMoment_quadratic A W (-s) (by exact_mod_cast hW) hs2 j
  simp only [neg_sq,neg_mul] at hn
  have hbound := sum_weighted_absTail_le (kernelNominalRows A) (kernelMultinomialWeight A)
    (fun C ↦ (C j : ℝ)-(A : ℝ)/3) (fun C _ ↦ kernelMultinomialWeight_nonneg A C)
    s (W*ε) (W*s^2) hs hp (by simpa only [mul_neg] using hn)
  have hexp : (W : ℝ)*s^2-s*(W*ε) = -(W : ℝ)*ε^2/4 := by unfold s; ring
  rw [hexp] at hbound
  exact hbound

end NHBandPoisson
