module

public import NHBandPoisson.CrossoverWickTraceSupport
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Ring

/-! Interpolation in the binomial basis converts the three positive
Wick pressure coefficients into the critical rank polynomial. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem eq_crossoverRankThree_binomial_interpolate (f : ℕ→ℝ) (A : ℕ→ℝ)
    (h : ∀ k,f k=∑ j∈Finset.range 4,(k.choose j:ℝ)*A j) (h₀ : f 0=0) (k : ℕ) :
    f k=(k:ℝ)*f 1+(k.choose 2:ℝ)*(f 2-2*f 1)+(k.choose 3:ℝ)*(f 3-3*f 2+3*f 1) := by
  have hExpand (n : ℕ) :
      f n=A 0+(n:ℝ)*A 1+(n.choose 2:ℝ)*A 2+(n.choose 3:ℝ)*A 3 := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right,
      Nat.cast_one,one_mul,zero_add] using h n
  have a₀ : A 0=0 := by
    have h := hExpand 0
    norm_num [Nat.choose,h₀] at h
    exact h.symm
  have h₁ := hExpand 1
  have h₂ := hExpand 2
  have h₃ := hExpand 3
  norm_num [Nat.choose,a₀] at h₁ h₂ h₃
  rw [hExpand k,a₀,h₁,h₂,h₃]
  ring

private theorem cast_crossoverRank_choose_three (k : ℕ) :
    (k.choose 3:ℝ)=(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)/6 := by
  induction k with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
    rw [show (k+1).choose 3=k.choose 2+k.choose 3 from Nat.choose_succ_succ k 2,
      Nat.cast_add,Nat.cast_choose_two,ih,Nat.cast_succ]
    ring

theorem crossoverPositiveCriticalPressure_eq_of_rankThree
    (p : ℕ→ℝ) (A : ℕ→ℝ)
    (h : ∀ k,p k=∑ j∈Finset.range 4,(k.choose j:ℝ)*A j)
    (h₀ : p 0=0) (h₁ : p 1=7/48) (h₂ : p 2=5/3) (h₃ : p 3=95/16) (k : ℕ) :
    p k=(11*(k:ℝ)^3-4*(k:ℝ))/48 := by
  rw [eq_crossoverRankThree_binomial_interpolate p A h h₀ k,h₁,h₂,h₃,
    Nat.cast_choose_two,cast_crossoverRank_choose_three]
  ring

theorem crossoverPositiveCriticalPressure_eq_of_quartic_and_cubic_rankThree
    (Q G : ℕ→ℝ) (A B : ℕ→ℝ)
    (hQ : ∀ k,Q k=∑ j∈Finset.range 4,(k.choose j:ℝ)*A j)
    (hG : ∀ k,G k=∑ j∈Finset.range 4,(k.choose j:ℝ)*B j)
    (hQ₀ : Q 0=0) (hG₀ : G 0=0)
    (s : ℝ)
    (hQ₁ : Q 1= -9/16+s/4) (hQ₂ : Q 2= -39/8+19*s/8) (hQ₃ : Q 3= -255/16+63*s/8)
    (hG₁ : G 1= -5/6+s/2) (hG₂ : G 2= -77/12+19*s/4) (hG₃ : G 3= -20+63*s/4)
    (k : ℕ) :
    -Q k+G k/2=(11*(k:ℝ)^3-4*(k:ℝ))/48 := by
  let p (n : ℕ) := -Q n+G n/2
  have hP (n : ℕ) : p n=∑ j∈Finset.range 4,(n.choose j:ℝ)*(-A j+B j/2) := by
    dsimp only [p]
    rw [hQ,hG,div_eq_mul_inv,Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  apply crossoverPositiveCriticalPressure_eq_of_rankThree p _ hP
  · simp [p,hQ₀,hG₀]
  · dsimp only [p]
    rw [hQ₁,hG₁]
    ring
  · dsimp only [p]
    rw [hQ₂,hG₂]
    ring
  · dsimp only [p]
    rw [hQ₃,hG₃]
    ring

end NHBandPoisson
