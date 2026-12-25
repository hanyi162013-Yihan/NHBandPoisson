module

public import NHBandPoisson.CrossoverRankOneAffineBorder
public import NHBandPoisson.CrossoverMixedDeterminantMoments

/-! The finite noncentral mixed cofactor moment is the determinant
moment of the exact affine Gaussian row mean and covariance. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal BigOperators ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q
local notation "J[" i "]" => (Fin 1 ⊕ SchurFlagFreeLabel S q i)

def crossoverRankOneAffineBorderRowCoefficients (u : U) (i j : R) : J[i]→ℂ :=
  if j=Sum.inl 0 then 0 else crossoverRankOneCenterRowCoefficients d q u i j

def crossoverRankOneAffineBorderMean (a z : ℂ) (u : U) (c : R→ℂ) : Matrix R R ℂ :=
  (crossoverRankOneAffineFrameMean d q a z u).updateCol (Sum.inl 0) c

def crossoverRankOneAffineBorderRow (a z : ℂ) (u : U) (c : R→ℂ)
    (i : R) (x : J[i]→ℂ) (j : R) : ℂ :=
  gaussianRowAction (crossoverRankOneAffineBorderRowCoefficients d q u i j) x +
    crossoverRankOneAffineBorderMean d q a z u c i j

theorem crossoverRankOneAffineBorder_eq_rowDet (a z : ℂ) (u : U) (c : R→ℂ) (x : Y) :
    crossoverRankOneAffineBorder d q a z u c x =
      (Matrix.of (fun i j ↦ crossoverRankOneAffineBorderRow d q a z u c i (x i) j)).det := by
  unfold crossoverRankOneAffineBorder
  congr 1
  ext i j
  by_cases h : j=Sum.inl 0
  · subst j
    simp [crossoverRankOneAffineBorderRow,crossoverRankOneAffineBorderRowCoefficients,
      crossoverRankOneAffineBorderMean,gaussianRowAction]
  · simp only [Matrix.updateCol_ne h,Matrix.of_apply,crossoverRankOneAffineBorderRow,
      crossoverRankOneAffineBorderMean,crossoverRankOneAffineBorderRowCoefficients,h,↓reduceIte]
    exact crossoverRankOneAffineFrameRow_eq d q a z u x i j

def crossoverRankOneBorderMixedRowMoment (σ : ℝ≥0) (u : U)
    (b c : Matrix R R ℂ) (i : R) : Matrix R R ℂ :=
  Matrix.of fun j k ↦
    ((2*(σ:ℝ):ℝ):ℂ) *
      (∑ r : J[i],crossoverRankOneAffineBorderRowCoefficients d q u i j r *
        conj (crossoverRankOneAffineBorderRowCoefficients d q u i k r)) +
    b i j * conj (c i k)

theorem integral_crossoverRankOneBorderRowDet_mul_conj (σ : ℝ≥0) (u : U)
    (b c : Matrix R R ℂ) :
    (∫ x : Y,
      (Matrix.of (fun i j ↦
        gaussianRowAction (crossoverRankOneAffineBorderRowCoefficients d q u i j) (x i) +
          b i j)).det *
      conj ((Matrix.of (fun i j ↦
        gaussianRowAction (crossoverRankOneAffineBorderRowCoefficients d q u i j) (x i) +
          c i j)).det) ∂schurFlagRegressionSampleLaw S q σ) =
      determinantMoment (crossoverRankOneBorderMixedRowMoment d q σ u b c) := by
  let μ (i : R) := Measure.pi (fun _ : J[i] ↦ circularGaussian σ)
  let A (i j : R) := crossoverRankOneAffineBorderRowCoefficients d q u i j
  let r (i : R) (x : J[i]→ℂ) (j : R) := gaussianRowAction (A i j) x + b i j
  let s (i : R) (x : J[i]→ℂ) (j : R) := gaussianRowAction (A i j) x + c i j
  have hInt (i j k : R) : Integrable (fun x ↦ r i x j * conj (s i x k)) (μ i) :=
    integrable_gaussianRowAffine_mul_conj σ (A i j) (A i k) (b i j) (c i k)
  change (∫ x : Y, (Matrix.of (fun i j ↦ r i (x i) j)).det *
    conj ((Matrix.of (fun i j ↦ s i (x i) j)).det) ∂Measure.pi μ) = _
  rw [integral_det_mul_conj_eq_determinantMoment μ r s hInt]
  congr 1
  funext i
  ext j k
  exact integral_gaussianRowAffine_mul_conj σ (A i j) (A i k) (b i j) (c i k)

def crossoverRankOneAffineMixedRowMoment (σ : ℝ≥0) (a z w : ℂ) (u : U)
    (b c : R→ℂ) (i : R) : Matrix R R ℂ :=
  crossoverRankOneBorderMixedRowMoment d q σ u
    (crossoverRankOneAffineBorderMean d q a z u b) (crossoverRankOneAffineBorderMean d q a w u c) i

theorem integral_crossoverRankOneAffineBorder_mul_conj (σ : ℝ≥0) (a z w : ℂ)
    (u : U) (b c : R→ℂ) :
    (∫ x : Y,crossoverRankOneAffineBorder d q a z u b x *
      conj (crossoverRankOneAffineBorder d q a w u c x) ∂schurFlagRegressionSampleLaw S q σ) =
      determinantMoment (crossoverRankOneAffineMixedRowMoment d q σ a z w u b c) := by
  simp only [crossoverRankOneAffineBorder_eq_rowDet]
  exact integral_crossoverRankOneBorderRowDet_mul_conj d q σ u
    (crossoverRankOneAffineBorderMean d q a z u b) (crossoverRankOneAffineBorderMean d q a w u c)

end NHBandPoisson
