module

public import NHBandPoisson.GaussianRowGramNonsingular

/-! The circular Gaussian array can be grouped by columns instead of
rows without changing its independent entry distribution. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped NNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

theorem measurePreserving_transpose_circularGaussianRowArray (σ : ℝ≥0) :
    MeasurePreserving (Matrix.transpose : Matrix I J ℂ → Matrix J I ℂ)
      (circularGaussianRowArrayLaw I J σ) (circularGaussianRowArrayLaw J I σ) := by
  let γ := circularGaussian σ
  let e := (Equiv.sigmaEquivProd I J).symm
  let d := (Equiv.sigmaEquivProd J I).symm
  let E := entryGroupsMeasurableEquiv (X := ℂ) e
  let D := entryGroupsMeasurableEquiv (X := ℂ) d
  let S := MeasurableEquiv.piCongrLeft (fun _ : J × I ↦ ℂ) (Equiv.prodComm I J)
  have hE := measurePreserving_entryGroups e γ
  have hD := measurePreserving_entryGroups d γ
  have hS := measurePreserving_piCongrLeft (fun _ : J × I ↦ γ) (Equiv.prodComm I J)
  have hQ := (hD.comp hS).comp (hE.symm E)
  change MeasurePreserving (D ∘ S ∘ E.symm) _ _ at hQ
  exact hQ

end NHBandPoisson
