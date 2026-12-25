module

public import PeriodicBands.BoundaryGaussianGroupSampling

/-! # Actual independent scalar Gaussian rows map to independent standard Gaussian Hilbert row groups -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def gaussianRowGroupReadout (n d : ℕ) (x : Fin n → Fin d → ℝ) :
    Fin n → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (x i)

theorem gaussian_row_group_readout_measurePreserving (n d : ℕ) :
    MeasurePreserving (gaussianRowGroupReadout n d)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => gaussianReal 0 1)))
      (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have hRow : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (standardGaussianRawRowLaw d) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact measurePreserving_pi (fun _ : Fin n => standardGaussianRawRowLaw d)
    (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d))) (fun _ => hRow)

end PeriodicBands
