module

public import PeriodicBands.GaussianMatchingCycleEstimate

/-! # Literal independent real Gaussian arrays map to the embedded complex Gaussian product law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def gaussianRealComplexArray {ι : Type*} (x : ι → ι → ℝ) : ι → ι → ℂ := fun i j => (x i j : ℂ)

theorem gaussian_real_complex_array_measurePreserving {ι : Type*} [Fintype ι] :
    MeasurePreserving (gaussianRealComplexArray (ι := ι))
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => gaussianReal 0 1)))
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => standardGaussianRealEntryLaw.complexLaw))) := by
  have hOne : MeasurePreserving Complex.ofReal (gaussianReal 0 1) standardGaussianRealEntryLaw.complexLaw :=
    ⟨by fun_prop, rfl⟩
  have hRow := measurePreserving_pi (fun _ : ι => gaussianReal 0 1)
    (fun _ : ι => standardGaussianRealEntryLaw.complexLaw) (fun _ => hOne)
  exact measurePreserving_pi (fun _ : ι => Measure.pi (fun _ : ι => gaussianReal 0 1))
    (fun _ : ι => Measure.pi (fun _ : ι => standardGaussianRealEntryLaw.complexLaw)) (fun _ => hRow)

theorem matching_gaussian_determinant_continuous {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (V : Matrix ι ι ℝ) (rows cols : ι → α) (z : ℂ) :
    Continuous (matchingGaussianDeterminant V rows cols z) := by
  unfold matchingGaussianDeterminant
  exact Continuous.matrix_det (by fun_prop)

theorem matching_gaussian_real_moment_integral {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (V : Matrix ι ι ℝ) (rows cols : ι → α) (z : ℂ) (k : ℕ) :
    (∫ x, ‖matchingGaussianDeterminant V rows cols z (gaussianRealComplexArray x)‖ ^ k
      ∂Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => gaussianReal 0 1))) =
    (∫ x, ‖matchingGaussianDeterminant V rows cols z x‖ ^ k
      ∂Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => standardGaussianRealEntryLaw.complexLaw))) := by
  have hMP := gaussian_real_complex_array_measurePreserving (ι := ι)
  have hm := ((matching_gaussian_determinant_continuous V rows cols z).norm.pow k).measurable
  rw [← hMP.map_eq]
  exact (integral_map hMP.measurable.aemeasurable hm.aestronglyMeasurable).symm

end PeriodicBands
