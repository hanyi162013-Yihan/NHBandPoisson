module

public import NHBandPoisson.CrossoverCholeskyCoordinateFlows

/-! Applying the new row's shear before the block-diagonal step gives
the exact left-endpoint update in normalized Cholesky coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "A[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "S[" k "]" => Matrix (Fin 1) (Fin k) ℂ
local notation "J[" k "]" => Matrix (Fin k⊕Fin 1) (Fin k⊕Fin 1) ℂ

def crossoverCholeskyRowState {k : ℕ} (A : A[k]) (s : S[k]) (a : ℝ) : J[k] :=
  Matrix.fromBlocks A 0 (s*A) ((Real.exp a:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ))

def crossoverCholeskyRowEulerIncrement {k : ℕ} (B : A[k]) (z : S[k]) (b : ℝ) : J[k] :=
  Matrix.fromBlocks 1 0 z 1 *
    Matrix.fromBlocks B 0 0 ((Real.exp b:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ))

theorem crossoverCholeskyRowState_mul_eulerIncrement {k : ℕ}
    (A B : A[k]) (hA : IsUnit A.det) (s z : S[k]) (a b : ℝ) :
    crossoverCholeskyRowState A s a*crossoverCholeskyRowEulerIncrement B z b =
      crossoverCholeskyRowState (A*B) (s+z*((Real.exp a:ℂ) • A⁻¹)) (a+b) := by
  unfold crossoverCholeskyRowState crossoverCholeskyRowEulerIncrement
  rw [← Matrix.mul_assoc,crossoverCholeskyRightShear_normalizedRow A hA,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,smul_smul,smul_zero,Matrix.mul_assoc,← Complex.ofReal_mul,← Real.exp_add,add_comm b a]

theorem crossoverCholeskyRowState_euler_product {k : ℕ}
    (B : ℕ → A[k]) (hB : ∀ n,IsUnit (B n).det) (z : ℕ → S[k]) (b : ℕ → ℝ)
    (A : ℕ → A[k]) (s : ℕ → S[k]) (a : ℕ → ℝ)
    (hA₀ : IsUnit (A 0).det)
    (hA : ∀ n,A (n+1)=A n*B n)
    (hs : ∀ n,s (n+1)=s n+z n*((Real.exp (a n):ℂ) • (A n)⁻¹))
    (ha : ∀ n,a (n+1)=a n+b n) :
    ∀ n,IsUnit (A n).det ∧
      crossoverCholeskyRowState (A n) (s n) (a n)=
        crossoverCholeskyRowState (A 0) (s 0) (a 0)*
          ((List.range n).map fun j ↦ crossoverCholeskyRowEulerIncrement (B j) (z j) (b j)).prod := by
  intro n
  induction n with
  | zero => exact ⟨hA₀,by simp⟩
  | succ n ih =>
    constructor
    · rw [hA n,Matrix.det_mul]
      exact ih.1.mul (hB n)
    · rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
        ← Matrix.mul_assoc,← ih.2,crossoverCholeskyRowState_mul_eulerIncrement _ _ ih.1,
        ← hA n,← hs n,← ha n]

end NHBandPoisson
