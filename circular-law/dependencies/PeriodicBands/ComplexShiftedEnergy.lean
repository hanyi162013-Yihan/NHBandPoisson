module

public import PeriodicBands.ComplexNoisePolynomialCutoff
public import PeriodicBands.OriginalShiftedEnergy
public import PeriodicBands.SingularHilbertSchmidtQuantile
public import PeriodicBands.SingularValueCompositionBounds

/-! # Actual shifted original matrices have the required energy budget

Only the finite second moments of the original entries and the bounded
operator norm of the deterministic mean are used.
-/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem complex_shifted_entry_square_integrable {m w : ℕ}
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ)
    (D : Matrix (Fin m) (Fin w) ℂ) (i : Fin m) (j : Fin w) :
    Integrable (fun x => ‖(complexRectangularNoise θ x + D) i j‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  let ν := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  have hBound : Integrable (fun x => 2 * ‖complexRectangularNoise θ x i j‖ ^ 2 + 2 * ‖D i j‖ ^ 2) ν :=
    ((complex_noise_entry_square_integrable laws θ i j).const_mul 2).add (integrable_const _)
  have hCont : Continuous (fun x => ‖(complexRectangularNoise θ x + D) i j‖ ^ 2) := by
    unfold complexRectangularNoise
    fun_prop
  apply hBound.mono' hCont.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact complex_norm_add_square_bound _ _

theorem complex_shifted_energy_integrable {m w : ℕ}
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ)
    (D : Matrix (Fin m) (Fin w) ℂ) :
    Integrable (fun x => ∑ i, ∑ j, ‖(complexRectangularNoise θ x + D) i j‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) :=
  integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => complex_shifted_entry_square_integrable laws θ D i j))

end PeriodicBands
