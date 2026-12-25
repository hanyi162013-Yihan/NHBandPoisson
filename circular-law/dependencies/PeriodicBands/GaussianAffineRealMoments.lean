module

public import PeriodicBands.GaussianRealArrayReadout
public import PeriodicBands.GaussianAffineCycleEstimate

/-! # Arbitrary complex affine Gaussian matrix polynomials have the same actual moments under real arrays and their complex embedding -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem gaussian_affine_phase_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : PermutationPhases ι) (b c : Matrix ι ι ℂ) :
    Continuous (independentPhaseValue w (singleShiftAffineFamily b c)) := by
  unfold independentPhaseValue phaseSum singleShiftAffineFamily
  fun_prop

theorem gaussian_affine_real_moment_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : PermutationPhases ι) (b c : Matrix ι ι ℂ) (k : ℕ) :
    (∫ x, ‖independentPhaseValue w (singleShiftAffineFamily b c) (gaussianRealComplexArray x)‖ ^ k
      ∂Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => gaussianReal 0 1))) =
    (∫ x, ‖independentPhaseValue w (singleShiftAffineFamily b c) x‖ ^ k
      ∂Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => standardGaussianRealEntryLaw.complexLaw))) := by
  have hMP := gaussian_real_complex_array_measurePreserving (ι := ι)
  have hm := ((gaussian_affine_phase_continuous w b c).norm.pow k).measurable
  rw [← hMP.map_eq]
  exact (integral_map hMP.measurable.aemeasurable hm.aestronglyMeasurable).symm

end PeriodicBands
