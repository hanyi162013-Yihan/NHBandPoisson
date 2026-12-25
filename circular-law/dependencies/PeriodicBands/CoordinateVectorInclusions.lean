module

public import PeriodicBands.GraphVolumeCoordinateCompression
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Euclidean coordinate inclusions and compressed matrix images -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def extendCoordinates {k w : ℕ} (c : Fin k ↪ Fin w) :
    EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin w) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ c

def restrictCoordinates {k w : ℕ} (r : Fin k → Fin w) (x : EuclideanSpace ℂ (Fin w)) :
    EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun i => x (r i))

theorem restrictCoordinates_norm_le {k w : ℕ} (r : Fin k → Fin w) (hr : Function.Injective r)
    (x : EuclideanSpace ℂ (Fin w)) : ‖restrictCoordinates r x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact nonnegative_sum_injective_le r hr (fun i => ‖x i‖ ^ 2) (fun _ => sq_nonneg _)

theorem extendCoordinates_expansion {k w : ℕ} (c : Fin k ↪ Fin w) (x : EuclideanSpace ℂ (Fin k)) :
    extendCoordinates c x = ∑ j, (x j) • PiLp.single 2 (c j) (1 : ℂ) := by
  have hx : x = ∑ j, (x j) • PiLp.single 2 j (1 : ℂ) := by
    ext i
    simp [PiLp.single_apply, Pi.single_apply]
  calc
    extendCoordinates c x = extendCoordinates c (∑ j, (x j) • PiLp.single 2 j (1 : ℂ)) := congrArg (extendCoordinates c) hx
    _ = _ := by
      rw [map_sum]
      simp only [map_smul, extendCoordinates, LinearIsometry.piLpExtendByZero_apply_single]

theorem extendCoordinates_apply_image {k w : ℕ} (c : Fin k ↪ Fin w)
    (x : EuclideanSpace ℂ (Fin k)) (i : Fin k) : extendCoordinates c x (c i) = x i := by
  rw [extendCoordinates_expansion]
  simp [Pi.single_apply, c.injective.eq_iff]

theorem extendCoordinates_apply_outside {k w : ℕ} (c : Fin k ↪ Fin w)
    (x : EuclideanSpace ℂ (Fin k)) (i : Fin w) (hi : i ∉ Set.range c) :
    extendCoordinates c x i = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero hi x

theorem extend_restrict_coordinates_eq {k w : ℕ} (c : Fin k ↪ Fin w)
    (x : EuclideanSpace ℂ (Fin w)) (hSupport : ∀ i, i ∉ Set.range c → x i = 0) :
    extendCoordinates c (restrictCoordinates c x) = x := by
  ext i
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    exact extendCoordinates_apply_image c _ j
  · exact (extendCoordinates_apply_outside c _ i hi).trans (hSupport i hi).symm

theorem matrix_apply_extend_coordinates {k w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (c : Fin k ↪ Fin w) (x : EuclideanSpace ℂ (Fin k)) :
    Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) A (extendCoordinates c x) =
      WithLp.toLp 2 (fun i => ∑ j, A i (c j) * x j) := by
  have hSingle (j : Fin k) : Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) A (PiLp.single 2 (c j) (1 : ℂ)) =
      WithLp.toLp 2 (A.col (c j)) := by
    change WithLp.toLp 2 (A *ᵥ Pi.single (c j) 1) = _
    rw [Matrix.mulVec_single_one]
  rw [extendCoordinates_expansion, map_sum]
  simp_rw [map_smul, hSingle]
  ext i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    Pi.smul_apply, Matrix.col_apply, smul_eq_mul, mul_comm]

theorem compressed_matrix_image_eq_restriction {k w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (r c : Fin k ↪o Fin w) (x : EuclideanSpace ℂ (Fin k)) :
    Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) (A.submatrix r c) x =
      restrictCoordinates r (Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) A (extendCoordinates c.toEmbedding x)) := by
  rw [matrix_apply_extend_coordinates]
  rfl

theorem compressed_matrix_image_norm_le {k w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (r c : Fin k ↪o Fin w) (x : EuclideanSpace ℂ (Fin k)) :
    ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) (A.submatrix r c) x‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) A (extendCoordinates c.toEmbedding x)‖ := by
  rw [compressed_matrix_image_eq_restriction]
  exact restrictCoordinates_norm_le r r.injective _

end PeriodicBands
