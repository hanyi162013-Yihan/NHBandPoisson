module

public import PeriodicBands.ProductCoordinateSampling
public import PeriodicBands.StandardGaussianRealEntry

/-! # The physical Gaussian row windows and each retained square are actual product-law projections of one global column array -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def scalarGaussianWindowColumn {w n : ℕ} (i : Fin n) (k : Fin (2 * w + 1)) : Fin (n + 2 * w) :=
  ⟨i.val + k.val, by omega⟩

def scalarGaussianPhysicalReadout {w n : ℕ} (x : Fin n → Fin (n + 2 * w) → ℝ) :
    Fin n → Fin (2 * w + 1) → ℝ := fun i k => x i (scalarGaussianWindowColumn i k)

theorem scalar_gaussian_window_column_injective {w n : ℕ} (i : Fin n) :
    Function.Injective (scalarGaussianWindowColumn (w := w) i) := by
  intro j k h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change i.val + j.val = i.val + k.val at hv
  omega

theorem scalar_gaussian_physical_readout_measurePreserving (w n : ℕ) :
    MeasurePreserving (scalarGaussianPhysicalReadout (w := w) (n := n))
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (n + 2 * w) => gaussianReal 0 1)))
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (2 * w + 1) => gaussianReal 0 1))) := by
  exact product_row_coordinate_sampling_measurePreserving (gaussianReal 0 1) scalarGaussianWindowColumn
    scalar_gaussian_window_column_injective

theorem scalar_gaussian_retained_readout_measurePreserving {w n : ℕ}
    (columns : Fin n → Fin (n + 2 * w)) (hColumns : Function.Injective columns) :
    MeasurePreserving (fun x : Fin n → Fin (n + 2 * w) → ℝ => fun i j => x i (columns j))
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (n + 2 * w) => gaussianReal 0 1)))
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => gaussianReal 0 1))) := by
  exact product_row_coordinate_sampling_measurePreserving (gaussianReal 0 1) (fun _ => columns) (fun _ => hColumns)

end PeriodicBands
