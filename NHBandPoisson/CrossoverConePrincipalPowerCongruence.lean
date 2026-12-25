module

public import NHBandPoisson.CrossoverConePrincipalPower

/-! A lower triangular positive-diagonal congruence translates the
logarithms of the Cholesky pivots by its own pivot logarithms. -/

public noncomputable section

open Function Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ

private theorem diagonal_mul_of_lowerTriangular {k : ℕ} {A B : M[k]}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (i : Fin k) :
    (A*B) i i = A i i*B i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
  rcases lt_or_gt_of_ne hji with h | h
  · rw [hB h,mul_zero]
  · rw [hA h,zero_mul]

private theorem eq_ofReal_re_of_complex_pos {z : ℂ} (hz : 0<z) : z = (z.re:ℂ) :=
  Complex.ext rfl (Complex.pos_iff.mp hz).2.symm

theorem crossoverConePrincipalLogDiagonal_congruence_of_lower {k : ℕ} (A : M[k+1])
    (hA : A.IsLowerTriangular) (hA₀ : ∀ i, 0<A i i) (Q : P[k+1]) :
    crossoverConePrincipalLogDiagonal (k+1) ((A*Q.val)*Aᴴ) =
      crossoverConePrincipalLogDiagonal (k+1) (A*Aᴴ) +
        crossoverConePrincipalLogDiagonal (k+1) Q.val := by
  let B := crossoverPositiveConeCholeskyFactor k Q
  let p := (crossoverPositiveConeCholeskyChart k).symm Q
  have hB : B*Bᴴ = Q.val := crossoverPositiveConeCholeskyFactor_gram k Q
  have hBL : B.IsLowerTriangular := (crossoverCholeskyStateFromEndpoints_lower_and_diag k p).1
  have hB₀ (i : Fin (k+1)) : 0<B i i := by
    change (0:ℂ) < (crossoverCholeskyStateFromEndpoints k p).2 i i
    rw [(crossoverCholeskyStateFromEndpoints_lower_and_diag k p).2 i]
    exact Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩
  have hAB : (A*B).IsLowerTriangular := hA.mul hBL
  have hD (i : Fin (k+1)) : (A*B) i i = (((A i i).re*(B i i).re:ℝ):ℂ) := by
    rw [diagonal_mul_of_lowerTriangular hA hBL,Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (eq_ofReal_re_of_complex_pos (hA₀ i)) (eq_ofReal_re_of_complex_pos (hB₀ i))
  have hAB₀ (i : Fin (k+1)) : 0<(A*B) i i := by
    rw [hD]
    exact Complex.pos_iff.mpr
      ⟨mul_pos (Complex.pos_iff.mp (hA₀ i)).1 (Complex.pos_iff.mp (hB₀ i)).1,rfl⟩
  have hC : (A*Q.val)*Aᴴ = (A*B)*(A*B)ᴴ := by
    rw [← hB,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hC,← hB,crossoverConePrincipalLogDiagonal_gram_of_lower hAB hAB₀,
    crossoverConePrincipalLogDiagonal_gram_of_lower hA hA₀,
    crossoverConePrincipalLogDiagonal_gram_of_lower hBL hB₀]
  funext i
  rw [Pi.add_apply,hD,Complex.ofReal_re,Real.log_mul (Complex.pos_iff.mp (hA₀ i)).1.ne'
    (Complex.pos_iff.mp (hB₀ i)).1.ne']
  ring

theorem crossoverConePrincipalPower_congruence_of_lower {k : ℕ} (s : V[k+1]) (A : M[k+1])
    (hA : A.IsLowerTriangular) (hA₀ : ∀ i, 0<A i i) (Q : P[k+1]) :
    crossoverConePrincipalPower s ((A*Q.val)*Aᴴ) =
      crossoverConePrincipalPower s (A*Aᴴ)*crossoverConePrincipalPower s Q.val := by
  unfold crossoverConePrincipalPower
  rw [crossoverConePrincipalLogDiagonal_congruence_of_lower A hA hA₀ Q,← Real.exp_add]
  congr 1
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

end NHBandPoisson
