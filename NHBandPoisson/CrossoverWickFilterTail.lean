module

public import NHBandPoisson.CrossoverWickSumVariance
public import NHBandPoisson.CrossoverScalarARPrecision

/-! The mean-square cost of discarding long lags in the Gaussian
filter used in the scalar crossover. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

def crossoverDiscardedWickLags (n m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
    (fun a ↦ m ≤ a.1 ∨ m ≤ a.2.1 ∨ m ≤ a.2.2)

private theorem sum_abs_prod_lags (w : ℕ → ℝ) (A B C : Finset ℕ) :
    (∑ a ∈ A ×ˢ (B ×ˢ C), |w a.1*w a.2.1*w a.2.2|) =
      (∑ j ∈ A, |w j|) * (∑ j ∈ B, |w j|) * (∑ j ∈ C, |w j|) := by
  simp only [Finset.sum_product,abs_mul,← Finset.mul_sum,← Finset.sum_mul]

theorem sum_abs_crossoverDiscardedWickLags_le (w : ℕ → ℝ) (n m : ℕ) :
    (∑ a ∈ crossoverDiscardedWickLags n m, |w a.1*w a.2.1*w a.2.2|) ≤
      3*(∑ j ∈ Finset.range n, |w j|)^2 * (∑ j ∈ Finset.Ico m n, |w j|) := by
  let R := Finset.range n
  let T := Finset.Ico m n
  let A := T ×ˢ (R ×ˢ R)
  let B := R ×ˢ (T ×ˢ R)
  let C := R ×ˢ (R ×ˢ T)
  have hS : crossoverDiscardedWickLags n m = A ∪ B ∪ C := by
    ext a
    simp only [crossoverDiscardedWickLags,A,B,C,R,T,Finset.mem_union,Finset.mem_filter,
      Finset.mem_product,Finset.mem_range,Finset.mem_Ico]
    tauto
  let f (a : ℕ × ℕ × ℕ) := |w a.1*w a.2.1*w a.2.2|
  have hf (a : ℕ × ℕ × ℕ) : 0 ≤ f a := abs_nonneg _
  have hUnion (E F : Finset (ℕ × ℕ × ℕ)) :
      (∑ a ∈ E ∪ F, f a) ≤ (∑ a ∈ E, f a)+(∑ a ∈ F, f a) := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hf a)
  have h := (hUnion (A ∪ B) C).trans (add_le_add_left (hUnion A B) _)
  change (∑ a ∈ crossoverDiscardedWickLags n m, f a) ≤ _
  rw [hS]
  refine h.trans_eq ?_
  dsimp only [A,B,C,f]
  rw [sum_abs_prod_lags,sum_abs_prod_lags,sum_abs_prod_lags]
  dsimp only [R,T]
  ring

theorem integral_sq_crossoverScalarDiscardedWickLags_le {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) {n m : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (e : Equiv.Perm (Fin n)) (offset : Fin 3 → ℕ) :
    let w := crossoverScalarARWeight q n
    let a (j : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![j.1+offset 0,j.2.1+offset 1,j.2.2+offset 2]
    (∫ x : Fin n → ℝ, (∑ j ∈ crossoverDiscardedWickLags n m,
      w j.1*w j.2.1*w j.2.2*crossoverNormalizedShiftedWickSum e (a j) x)^2
      ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      162*(12/δ^2)^6*(1-δ/2)^(2*m) := by
  intro w a
  let F := ∑ j ∈ Finset.range n, |w j|
  let T := ∑ j ∈ Finset.Ico m n, |w j|
  let K := 12/δ^2
  let r := 1-δ/2
  have hF : F ≤ K := by
    have h := sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ₁ hbulk hn (Nat.zero_le n)
    simpa [F,K,w,Nat.Ico_zero_eq_range] using h
  have hT : T ≤ K*r^m := sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ₁ hbulk hn hm
  have hCoef : (∑ j ∈ crossoverDiscardedWickLags n m, |w j.1*w j.2.1*w j.2.2|) ≤
      3*K^3*r^m := by
    refine (sum_abs_crossoverDiscardedWickLags_le w n m).trans ?_
    change 3*F^2*T ≤ _
    have hF₀ : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hT₀ : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF₀ hF 2) (by norm_num))
      hT hT₀ (by positivity)).trans_eq ?_
    ring
  refine (integral_sq_crossoverWeightedWickSum_le _ e a
    (fun j ↦ w j.1*w j.2.1*w j.2.2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hCoef 2) (by norm_num)).trans_eq ?_
  rw [show 2*m=m*2 by omega,pow_mul]
  change 18*(3*K^3*r^m)^2 = 162*K^6*(r^m)^2
  ring

end NHBandPoisson
