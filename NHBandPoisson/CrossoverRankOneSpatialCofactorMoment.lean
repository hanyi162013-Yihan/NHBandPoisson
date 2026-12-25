module

public import NHBandPoisson.CrossoverRankOneSpatialRegression
public import NHBandPoisson.CrossoverRankOneAffineCofactorMoment

/-! The finite spatial mixed cofactor moment uses the unchanged central
row covariance and the exact spatial affine means. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

def crossoverRankOneSpatialFrameMean (a z : R→ℂ) (u : U) : Matrix R R ℂ :=
  Matrix.diagonal a * (crossoverRankOneRegressedMatrix d q 1 u 0 * u.val) -
    Matrix.diagonal z * u.val

def crossoverRankOneSpatialBorderMean (a z : R→ℂ) (u : U) (b : R→ℂ) : Matrix R R ℂ :=
  (crossoverRankOneSpatialFrameMean d q a z u).updateCol (Sum.inl 0) b

def crossoverRankOneSpatialBorder (a z : R→ℂ) (u : U) (b : R→ℂ) (x : Y) : ℂ :=
  (((crossoverRankOneSpatialRegressedMatrix d q a u x - Matrix.diagonal z) * u.val).updateCol
    (Sum.inl 0) b).det

theorem crossoverRankOneSpatialFrameRow_eq (a z : R→ℂ) (u : U) (x : Y) (i j : R) :
    ((crossoverRankOneSpatialRegressedMatrix d q a u x - Matrix.diagonal z) * u.val) i j =
      gaussianRowAction (crossoverRankOneCenterRowCoefficients d q u i j) (x i) +
        crossoverRankOneSpatialFrameMean d q a z u i j := by
  rw [crossoverRankOneSpatialRegressedMatrix_eq_center_add_mean, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_assoc]
  simp only [Matrix.sub_apply, Matrix.add_apply, crossoverRankOneSpatialFrameMean,
    crossoverRankOneCenterRow_eq]
  ring

theorem crossoverRankOneSpatialBorder_eq_rowDet (a z : R→ℂ) (u : U) (b : R→ℂ) (x : Y) :
    crossoverRankOneSpatialBorder d q a z u b x =
      (Matrix.of (fun i j ↦
        gaussianRowAction (crossoverRankOneAffineBorderRowCoefficients d q u i j) (x i) +
          crossoverRankOneSpatialBorderMean d q a z u b i j)).det := by
  unfold crossoverRankOneSpatialBorder
  congr 1
  ext i j
  by_cases h : j=Sum.inl 0
  · subst j
    simp [crossoverRankOneSpatialBorderMean, crossoverRankOneAffineBorderRowCoefficients,
      gaussianRowAction]
  · simp only [Matrix.updateCol_ne h, Matrix.of_apply, crossoverRankOneSpatialBorderMean,
      crossoverRankOneAffineBorderRowCoefficients, h, ↓reduceIte]
    exact crossoverRankOneSpatialFrameRow_eq d q a z u x i j

theorem integral_crossoverRankOneSpatialBorder_mul_conj (σ : ℝ≥0) (a z w : R→ℂ)
    (u : U) (b c : R→ℂ) :
    (∫ x : Y, crossoverRankOneSpatialBorder d q a z u b x *
      conj (crossoverRankOneSpatialBorder d q a w u c x) ∂schurFlagRegressionSampleLaw S q σ) =
      determinantMoment (crossoverRankOneBorderMixedRowMoment d q σ u
        (crossoverRankOneSpatialBorderMean d q a z u b)
        (crossoverRankOneSpatialBorderMean d q a w u c)) := by
  simp only [crossoverRankOneSpatialBorder_eq_rowDet]
  exact integral_crossoverRankOneBorderRowDet_mul_conj d q σ u
    (crossoverRankOneSpatialBorderMean d q a z u b) (crossoverRankOneSpatialBorderMean d q a w u c)

end NHBandPoisson
