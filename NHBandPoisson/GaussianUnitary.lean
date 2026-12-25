module

public import NHBandPoisson.GaussianRegression
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! Unitary invariance of homogeneous circular Gaussian vectors. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal ComplexConjugate Matrix Kronecker

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sum_norm_sq_vecMul_of_mul_conjTranspose_eq_one {J : Type*} [Fintype J]
    (U : Matrix I J ℂ)
    (hU : U * Uᴴ = 1) (a : I → ℂ) :
    (∑ i, ‖(a ᵥ* U) i‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  have he : (fun i ↦ conj ((a ᵥ* U) i)) = Uᴴ *ᵥ (fun i ↦ conj (a i)) := by
    funext i
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  apply Complex.ofReal_injective
  rw [← sum_mul_conj_eq_norm_sq (a ᵥ* U), ← sum_mul_conj_eq_norm_sq a]
  change (a ᵥ* U) ⬝ᵥ (fun i ↦ conj ((a ᵥ* U) i)) = a ⬝ᵥ (fun i ↦ conj (a i))
  rw [he, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]

/-- Orthonormal row forms of a homogeneous circular Gaussian vector are
independent circular Gaussians with the same coordinate variance. -/
theorem map_circularGaussian_pi_mulVec {J : Type*} [Fintype J]
    (σ : ℝ≥0) (U : Matrix I J ℂ) (hU : U * Uᴴ = 1) :
    (Measure.pi fun _ : J ↦ circularGaussian σ).map (fun x ↦ U *ᵥ x) =
      Measure.pi fun _ : I ↦ circularGaussian σ := by
  apply map_circularGaussian_pi_eq_of_preserves_forms σ _
    (continuous_const.matrix_mulVec continuous_id).measurable
  intro a
  refine ⟨a ᵥ* U, ?_, sum_norm_sq_vecMul_of_mul_conjTranspose_eq_one U hU a⟩
  intro x
  exact Matrix.dotProduct_mulVec _ _ _

theorem transpose_mul_conjTranspose_eq_one (U : Matrix I I ℂ) (hU : Uᴴ * U = 1) :
    Uᵀ * (Uᵀ)ᴴ = 1 := by
  have he : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by ext i j; rfl
  rw [he, ← Matrix.transpose_mul, hU, Matrix.transpose_one]

theorem sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one (U : Matrix I I ℂ)
    (hU : Uᴴ * U = 1) (a : I → ℂ) :
    (∑ i, ‖(U *ᵥ a) i‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  simpa only [Matrix.vecMul_transpose] using
    sum_norm_sq_vecMul_of_mul_conjTranspose_eq_one Uᵀ (transpose_mul_conjTranspose_eq_one U hU) a

theorem map_circularGaussian_pi_vecMul (σ : ℝ≥0) (U : Matrix I I ℂ) (hU : Uᴴ * U = 1) :
    (Measure.pi fun _ : I ↦ circularGaussian σ).map (fun x ↦ x ᵥ* U) =
      Measure.pi fun _ : I ↦ circularGaussian σ := by
  simpa only [Matrix.mulVec_transpose] using
    map_circularGaussian_pi_mulVec σ Uᵀ (transpose_mul_conjTranspose_eq_one U hU)

/-- Vectorizing a Gaussian block gives invariance under independent unitary
changes of basis on its rows and columns. -/
theorem map_circularGaussian_pi_block (σ : ℝ≥0) {J : Type*} [Fintype J] [DecidableEq J]
    (U : Matrix I I ℂ) (V : Matrix J J ℂ) (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    (Measure.pi fun _ : J × I ↦ circularGaussian σ).map
      (fun x ↦ (U * Matrix.of (fun i j ↦ x (j, i)) * Vᴴ).vec) =
        Measure.pi fun _ : J × I ↦ circularGaussian σ := by
  let K : Matrix (J × I) (J × I) ℂ := (Vᴴ)ᵀ ⊗ₖ U
  have hV' : (Vᴴ)ᵀ * ((Vᴴ)ᵀ)ᴴ = 1 :=
    transpose_mul_conjTranspose_eq_one Vᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using hV)
  have hK : K * Kᴴ = 1 := by
    unfold K
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV', Matrix.one_kronecker_one]
  have he : (fun x : J × I → ℂ ↦ (U * Matrix.of (fun i j ↦ x (j, i)) * Vᴴ).vec) =
      fun x ↦ K *ᵥ x := by
    funext x
    let A := Matrix.of (fun i j ↦ x (j, i))
    change (U * A * Vᴴ).vec = K *ᵥ A.vec
    rw [show K *ᵥ A.vec = (U * A * ((Vᴴ)ᵀ)ᵀ).vec from Matrix.kronecker_mulVec_vec _ _ _,
      Matrix.transpose_transpose]
  rw [he]
  exact map_circularGaussian_pi_mulVec σ K hK

end NHBandPoisson
