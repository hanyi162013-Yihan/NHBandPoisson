module

public import PeriodicBands.GaussianExceptionalRowControls

/-! # Actual independent unbounded Gaussian affine determinant polynomials obey the cycle fourth-moment comparison directly, without auxiliary row signs -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem gaussian_exceptional_phase_fourth_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : PermutationPhases ι) (d : ι → ι) (b c : Matrix ι ι ℂ)
    (hOff : ∀ i j, j ≠ d i → b i j = 0)
    (hPositive : 0 < Matrix.permanent (fun i j => ‖b i j‖ ^ 2 + ‖c i j‖ ^ 2)) :
    let V := fun i j => ‖b i j‖ ^ 2 + ‖c i j‖ ^ 2
    let k := fun i j => gaussianShiftFourthRatio (‖c i j‖ ^ 2) (‖b i j‖ ^ 2)
    let hV := fun i j => add_nonneg (sq_nonneg ‖b i j‖) (sq_nonneg ‖c i j‖)
    Integrable (fun x => ‖independentPhaseValue w (fun i j u => b i j + c i j * u) x‖ ^ 4)
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => standardGaussianRealEntryLaw.complexLaw))) ∧
    (∫ x, ‖independentPhaseValue w (fun i j u => b i j + c i j * u) x‖ ^ 4
      ∂Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => standardGaussianRealEntryLaw.complexLaw))) ≤
      Matrix.permanent V ^ 2 * pairCycleExpectation V hV hPositive k := by
  exact exceptional_independent_phase_fourth_bound w
    (fun i => standard_gaussian_exceptional_row_fourth_controls (d i) (b i) (c i) (hOff i)) hPositive

end PeriodicBands
