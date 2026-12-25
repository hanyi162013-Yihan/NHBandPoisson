module

public import NHBandPoisson.UnitaryRowFrameHaarLaw
public import NHBandPoisson.BoxResolventMoments
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! A rectangular complex matrix with nonsingular row Gram matrix
can be normalized to an orthonormal frame by its inverse square root. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def complexRowGram (z : Matrix I J ℂ) : Matrix I I ℂ := z * zᴴ

theorem continuous_complexRowGram : Continuous (complexRowGram (I := I) (J := J)) :=
  continuous_id.matrix_mul continuous_id.matrix_conjTranspose

theorem posSemidef_complexRowGram (z : Matrix I J ℂ) : (complexRowGram z).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose z

theorem complexRowGram_mul_unitary (z : Matrix I J ℂ) (U : ComplexUnitary J) :
    complexRowGram (z * U.val) = complexRowGram z := by
  unfold complexRowGram
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.val,
    complexUnitary_mul_conjTranspose, Matrix.one_mul]

def polarNormalizedComplexRows (z : Matrix I J ℂ) : Matrix I J ℂ :=
  (CFC.sqrt (complexRowGram z))⁻¹ * z

theorem continuous_complexRowGram_sqrt :
    Continuous (fun z : Matrix I J ℂ ↦ CFC.sqrt (complexRowGram z)) := by
  exact CFC.continuousOn_sqrt.comp_continuous continuous_complexRowGram
    (fun z ↦ (posSemidef_complexRowGram z).nonneg)

theorem measurable_polarNormalizedComplexRows : Measurable (polarNormalizedComplexRows (I := I) (J := J)) := by
  let F (z : Matrix I J ℂ) := (CFC.sqrt (complexRowGram z))⁻¹
  have hF : Measurable F := measurable_complexMatrixInverse.comp continuous_complexRowGram_sqrt.measurable
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun z : Matrix I J ℂ ↦ ∑ k, F z i k * z k j)
  exact Finset.measurable_fun_sum _ fun k _ ↦
    (((measurable_pi_apply k).comp (measurable_pi_apply i)).comp hF).mul
      ((measurable_pi_apply j).comp (measurable_pi_apply k))

theorem polarNormalizedComplexRows_mul_unitary (z : Matrix I J ℂ) (U : ComplexUnitary J) :
    polarNormalizedComplexRows (z * U.val) = polarNormalizedComplexRows z * U.val := by
  unfold polarNormalizedComplexRows
  rw [complexRowGram_mul_unitary, Matrix.mul_assoc]

set_option maxHeartbeats 2000000 in
theorem polarNormalizedComplexRows_mul_conjTranspose (z : Matrix I J ℂ)
    (hG : IsUnit (complexRowGram z).det) :
    polarNormalizedComplexRows z * (polarNormalizedComplexRows z)ᴴ = 1 := by
  let A := CFC.sqrt (complexRowGram z)
  have hA : Aᴴ = A := (CFC.sqrt_nonneg (complexRowGram z)).isSelfAdjoint
  have hSq : A * A = complexRowGram z := CFC.sqrt_mul_sqrt_self _ (posSemidef_complexRowGram z).nonneg
  have hAd : IsUnit A.det := by
    have h := hG
    rw [← hSq, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  change (A⁻¹ * z) * (A⁻¹ * z)ᴴ = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hA]
  calc
    _ = A⁻¹ * complexRowGram z * A⁻¹ := by simp [complexRowGram, Matrix.mul_assoc]
    _ = (A⁻¹ * A) * (A * A⁻¹) := by rw [← hSq]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul A hAd, Matrix.mul_nonsing_inv A hAd, Matrix.one_mul]

end NHBandPoisson
