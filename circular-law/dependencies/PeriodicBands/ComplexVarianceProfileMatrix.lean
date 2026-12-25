module

public import PeriodicBands.ComplexSingleEntryComparison

/-! # Literal variance-profile matrices with independent complex labels -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
namespace PeriodicBands
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def complexVarianceProfileMatrix (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (x : ι × ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => (Real.sqrt (S i j) : ℂ) * x (i, j) + D i j

theorem complexVarianceProfileMatrix_measurable (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) :
    Measurable (complexVarianceProfileMatrix S D) := by
  have h : Continuous (complexVarianceProfileMatrix S D) := by unfold complexVarianceProfileMatrix; fun_prop
  exact h.measurable

theorem complexVarianceProfileMatrix_update (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (x : ι × ι → ℂ) (i j : ι) (y : ℂ) :
    complexVarianceProfileMatrix S D (Function.update x (i, j) y) =
      complexVarianceProfileMatrix S D x + Matrix.single i j ((Real.sqrt (S i j) : ℂ) * (y - x (i, j))) := by
  ext k l
  by_cases hk : k = i
  · subst k
    by_cases hl : l = j
    · subst l
      simp only [complexVarianceProfileMatrix, Function.update_self, Matrix.add_apply,
        Matrix.single_apply, and_self, ite_true]
      ring
    · simp [complexVarianceProfileMatrix, Function.update_of_ne (show (i, l) ≠ (i, j) by simpa),
        Matrix.single_apply, hl, Ne.symm hl]
  · simp [complexVarianceProfileMatrix,
      Function.update_of_ne (show (k, l) ≠ (i, j) by intro h; exact hk (Prod.mk.inj h).1),
      Matrix.single_apply, hk, Ne.symm hk]

end PeriodicBands
