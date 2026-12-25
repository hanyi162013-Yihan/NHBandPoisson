module

public import PeriodicBands.FiniteOrthogonalCoefficientEnergy
public import PeriodicBands.ComplexRectangularRowTensors
public import PeriodicBands.ComplexScalarWordMinorMultilinear

/-! # Every augmented row-multilinear polynomial has exact coefficient second moment under arbitrary original centered unit-variance entry laws -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
open EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem complex_augmented_multilinear_expansion {m d : ℕ}
    (q : MultilinearMap ℂ (fun _ : Fin m => Option (Fin d) → ℂ) ℂ) (x : Fin m → Fin d → ℂ) :
    q (fun i k => Option.elim k (1 : ℂ) (fun j => x i j)) =
      ∑ a : Fin m → Option (Fin d), q (fun i => Pi.single (a i) 1) * complexRectangularRowTensor a x := by
  classical
  have hVec (i : Fin m) : (fun k => Option.elim k (1 : ℂ) (fun j => x i j)) =
      ∑ k : Option (Fin d), complexRowLabel k (x i) • Pi.single k (1 : ℂ) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    cases j <;> rfl
  calc
    _ = q (fun i => ∑ k : Option (Fin d), complexRowLabel k (x i) • Pi.single k (1 : ℂ)) :=
      congrArg q (funext hVec)
    _ = ∑ a : Fin m → Option (Fin d), q (fun i => complexRowLabel (a i) (x i) • Pi.single (a i) (1 : ℂ)) := q.map_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [q.map_smul_univ, smul_eq_mul, mul_comm]
      rfl

theorem complex_augmented_multilinear_second_moment {m d : ℕ}
    (laws : Fin m → Fin d → CenteredUnitLaw)
    (q : MultilinearMap ℂ (fun _ : Fin m => Option (Fin d) → ℂ) ℂ) :
    Integrable (fun x => ‖q (fun i k => Option.elim k (1 : ℂ) (fun j => x i j))‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ∧
    (∫ x, ‖q (fun i k => Option.elim k (1 : ℂ) (fun j => x i j))‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      ∑ a : Fin m → Option (Fin d), ‖q (fun i => Pi.single (a i) 1)‖ ^ 2 := by
  simp_rw [complex_augmented_multilinear_expansion q]
  simpa only [one_mul] using finite_orthogonal_coefficient_energy _
    (fun a : Fin m → Option (Fin d) => q (fun i => Pi.single (a i) 1)) complexRectangularRowTensor 1
    (complex_rectangular_row_tensor_gram_integrable laws) (complex_rectangular_row_tensor_gram laws)

theorem complex_augmented_multilinear_second_moment_law_invariant {m d : ℕ}
    (laws laws' : Fin m → Fin d → CenteredUnitLaw)
    (q : MultilinearMap ℂ (fun _ : Fin m => Option (Fin d) → ℂ) ℂ) :
    (∫ x, ‖q (fun i k => Option.elim k (1 : ℂ) (fun j => x i j))‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
    (∫ x, ‖q (fun i k => Option.elim k (1 : ℂ) (fun j => x i j))‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws' i j).law))) := by
  rw [(complex_augmented_multilinear_second_moment laws q).2,
    (complex_augmented_multilinear_second_moment laws' q).2]

end PeriodicBands
