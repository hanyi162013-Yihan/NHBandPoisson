module

public import PeriodicBands.OriginalDeterminantSecondMoment
public import PeriodicBands.RegularizedEntryLipschitz

/-! # A nonzero diagonal noise monomial makes the original determinant second moment positive -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem determinant_row_choice_energy_positive_of_diagonal {ι : Type*}
    [Fintype ι] [DecidableEq ι] (K D : Matrix ι ι ℂ) (hK : ∀ i, K i i ≠ 0) :
    0 < determinantRowChoiceEnergy K D := by
  classical
  let a : ι → Option ι := fun i => some i
  have hMatrix : (fun i => rowChoiceVector K D i (a i) : Matrix ι ι ℂ) =
      Matrix.diagonal (fun i => K i i) := by
    ext i j
    simp only [a, rowChoiceVector, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hNonzero : rowChoiceDeterminant K D a ≠ 0 := by
    rw [rowChoiceDeterminant, hMatrix, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hK i)
  exact (sq_pos_of_pos (norm_pos_iff.mpr hNonzero)).trans_le
    (Finset.single_le_sum (f := fun b : ι → Option ι => ‖rowChoiceDeterminant K D b‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a))

theorem original_profile_determinant_second_moment_positive {M : ℕ}
    (laws : Fin M → Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hDiag : ∀ i, 0 < S i i) (z : ℂ) :
    0 < ∫ x : Fin M → Fin M → ℝ, ‖(varianceProfileMatrix S 0 (Function.uncurry x) - z • 1).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)) := by
  have hMatrix (x : Fin M → Fin M → ℝ) :
      varianceProfileMatrix S 0 (Function.uncurry x) - z • 1 =
        fun i j => (Real.sqrt (S i j) : ℂ) * (x i j : ℂ) + (-z • (1 : Matrix (Fin M) (Fin M) ℂ)) i j := by
    ext i j
    simp only [varianceProfileMatrix, Matrix.sub_apply, Matrix.zero_apply, add_zero,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Function.uncurry_apply_pair]
    ring
  simp_rw [hMatrix, original_deformed_determinant_second_moment]
  apply determinant_row_choice_energy_positive_of_diagonal
  intro i
  exact_mod_cast (Real.sqrt_pos.mpr (hDiag i)).ne'

end PeriodicBands
