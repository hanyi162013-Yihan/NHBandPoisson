module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Top powers of sums of commuting square-zero coefficients. -/

@[expose] public section

namespace NHBandPoisson

variable {A : Type*} [Ring A]

private theorem nsmul_mul_of_ring (n : ℕ) (a b : A) : (n • a)*b = n • (a*b) := by
  simp only [nsmul_eq_mul,mul_assoc]

theorem commute_add_pow_succ_of_sq_zero {a b : A} (h : Commute a b) (hb : b^2 = 0) (n : ℕ) :
    (a+b)^(n+1) = a^(n+1) + (n+1) • (a^n*b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+b),ih,add_mul,mul_add,nsmul_mul_of_ring,mul_add]
    have h₁ : (a^n*b)*a = a^(n+1)*b := by rw [mul_assoc,← h.eq,← mul_assoc,← pow_succ]
    have h₀ : (a^n*b)*b = 0 := by rw [mul_assoc,← pow_two,hb,mul_zero]
    rw [h₁,h₀,add_zero,← pow_succ a,add_assoc]
    rw [add_nsmul (a^(n+1)*b) (n+1) 1,one_nsmul,add_comm (a^(n+1)*b)]

private theorem commute_list_sum {a : A} (s : List A)
    (h : ∀ b ∈ s, Commute b a) : Commute s.sum a := by
  induction s with
  | nil => exact Commute.zero_left _
  | cons b s ih =>
    rw [List.sum_cons]
    exact (h b (by simp)).add_left (ih (fun c hc ↦ h c (by simp [hc])))

theorem top_pow_list_sum_commuting_squareZero (xs : List A)
    (hc : xs.Pairwise Commute) (hz : ∀ a ∈ xs, a^2 = 0) :
    xs.sum^xs.length = xs.length.factorial • xs.prod ∧ xs.sum^(xs.length+1) = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hc
    obtain ⟨hTop,hZero⟩ := ih htail (fun a ha ↦ hz a (by simp [ha]))
    have ha : a^2 = 0 := hz a (by simp)
    have hComm : Commute xs.sum a := commute_list_sum xs (fun b hb ↦ (hhead b hb).symm)
    have hProd : Commute a xs.prod := Commute.list_prod_right xs a hhead
    rw [List.length_cons,List.sum_cons,List.prod_cons,add_comm a]
    constructor
    · rw [commute_add_pow_succ_of_sq_zero hComm ha,hZero,zero_add,hTop,nsmul_mul_of_ring,← mul_nsmul',← hProd.eq,Nat.factorial_succ]
    · rw [commute_add_pow_succ_of_sq_zero hComm ha,hZero,zero_mul,nsmul_zero,add_zero,pow_succ,hZero,zero_mul]

end NHBandPoisson
