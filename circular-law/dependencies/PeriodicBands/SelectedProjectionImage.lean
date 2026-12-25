module

public import PeriodicBands.ProjectionSelectorSampling
public import PeriodicBands.ComplexColumnSelection

/-! # The actual original sample split into selected columns and an outside shift -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def projectionUnselectedVector {ι : Type*} (x : ι → ProjectionSelectorAux) : ι → ℝ :=
  fun j => if (x j).1 then 0 else (x j).2

theorem projectionPattern_affine_image {κ ι : Type*} [Fintype ι]
    (T : Matrix κ ι ℂ) (x : ι → ProjectionSelectorAux) (y : ι → ℝ) (b : κ → ℂ) (i : κ) :
    (T *ᵥ (fun j => (projectionPatternSample (x, y) j : ℂ))) i + b i =
      (complexSelectedColumns T (fun j => (x j).1) *ᵥ (fun j => (y j : ℂ))) i +
        (b i + (T *ᵥ (fun j => (projectionUnselectedVector x j : ℂ))) i) := by
  have hTerm (j : ι) : T i j * (projectionPatternSample (x, y) j : ℂ) =
      complexSelectedColumns T (fun j => (x j).1) i j * (y j : ℂ) +
        T i j * (projectionUnselectedVector x j : ℂ) := by
    cases h : (x j).1 <;>
      simp [projectionPatternSample, directSelectedSample, complexSelectedColumns, projectionUnselectedVector, h]
  simp only [Matrix.mulVec, dotProduct, hTerm, Finset.sum_add_distrib]
  ring

end PeriodicBands
