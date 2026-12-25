module

public import NHBandPoisson.OpenKernelFullRegression

/-! Output rotation of the actual Gaussian full-regression law. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem continuous_openKernelFullResidual (v : BandVector W ℓ) :
    Continuous (openKernelFullResidual v) := by
  apply continuous_pi
  intro r
  exact (continuous_gaussianRowResidual _).comp (continuous_apply r)

/-- Regressing the shifted Gaussian under a blockwise change of output
basis gives the rotated full-regression law, including its new mean. -/
theorem openMatrixLaw_map_projectedKernelRegression (v : BandVector W ℓ) (z : ℂ)
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1) :
    (openMatrixLaw W ℓ).map (fun A ↦ openKernelFullResidual v (A - z • diagonalBlockMatrix U)) =
      (openMatrixLaw W ℓ).map (fun A ↦
        diagonalBlockMatrix U * openKernelFullResidual v (shiftedBandMatrix A z)) := by
  let D := diagonalBlockMatrix U
  let R (A : BandMatrix W ℓ) := openKernelFullResidual v (A - z • D)
  let L (A : BandMatrix W ℓ) := D * A
  have hR : Measurable R := ((continuous_openKernelFullResidual v).comp
    (continuous_id.sub continuous_const)).measurable
  have hL : Measurable L := (continuous_const.mul continuous_id).measurable
  have he : R ∘ L = fun A ↦ D * openKernelFullResidual v (shiftedBandMatrix A z) := by
    funext A
    have hS : D * A - z • D = D * shiftedBandMatrix A z := by
      rw [shiftedBandMatrix, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    change openKernelFullResidual v (D * A - z • D) = _
    rw [hS, openKernelFullResidual_mul_diagonalBlock]
  change (openMatrixLaw W ℓ).map R = _
  rw [← he, ← Measure.map_map hR hL,
    show (openMatrixLaw W ℓ).map L = openMatrixLaw W ℓ from
      openMatrixLaw_map_diagonalBlock_mul U hU]

/-- Taking any measurable projection of the output, in particular retaining
all but one row, preserves the equality of the two regression laws. -/
theorem openMatrixLaw_map_projectedKernelRegression_mark {T : Type*} [MeasurableSpace T]
    (v : BandVector W ℓ) (z : ℂ)
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    {P : BandMatrix W ℓ → T} (hP : Measurable P) :
    (openMatrixLaw W ℓ).map (fun A ↦ P (openKernelFullResidual v (A - z • diagonalBlockMatrix U))) =
      (openMatrixLaw W ℓ).map (fun A ↦
        P (diagonalBlockMatrix U * openKernelFullResidual v (shiftedBandMatrix A z))) := by
  have hL : Measurable (fun A : BandMatrix W ℓ ↦
      openKernelFullResidual v (A - z • diagonalBlockMatrix U)) :=
    ((continuous_openKernelFullResidual v).comp (continuous_id.sub continuous_const)).measurable
  have hR : Measurable (fun A : BandMatrix W ℓ ↦
      diagonalBlockMatrix U * openKernelFullResidual v (shiftedBandMatrix A z)) :=
    (continuous_const.mul ((continuous_openKernelFullResidual v).comp
      (continuous_shiftedBandMatrix z))).measurable
  let μ := openMatrixLaw W ℓ
  have h := congrArg (fun η : Measure (BandMatrix W ℓ) ↦ η.map P)
    (openMatrixLaw_map_projectedKernelRegression v z U hU)
  change (μ.map _).map P = (μ.map _).map P at h
  rw [Measure.map_map hP hL, Measure.map_map hP hR] at h
  exact h

end NHBandPoisson
