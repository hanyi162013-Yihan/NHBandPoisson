module

public import NHBandPoisson.UnitaryHaarSymmetries
public import NHBandPoisson.GinibreNormalCompressionCore
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Simultaneously relabeling rows and columns transports normalized unitary Haar measure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem continuous_ginibreUnitaryReindex (e : I ≃ J) : Continuous (ginibreUnitaryReindex e) := by
  have h (i j : J) : Continuous (fun u : ComplexUnitary I ↦ u.val (e.symm i) (e.symm j)) :=
    (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp continuous_subtype_val)
  exact (continuous_pi fun i ↦ continuous_pi fun j ↦ h i j).subtype_mk _

theorem measurePreserving_ginibreUnitaryReindex (e : I ≃ J) :
    MeasurePreserving (ginibreUnitaryReindex e) (complexUnitaryHaar I) (complexUnitaryHaar J) := by
  let : (complexUnitaryHaar I).IsHaarMeasure := by
    rw [complexUnitaryHaar_eq_haarMeasure]
    infer_instance
  let : (complexUnitaryHaar J).IsHaarMeasure := by
    rw [complexUnitaryHaar_eq_haarMeasure]
    infer_instance
  exact (ginibreUnitaryReindex e).toMonoidHom.measurePreserving
    (continuous_ginibreUnitaryReindex e) (ginibreUnitaryReindex e).surjective (by simp)

end NHBandPoisson
