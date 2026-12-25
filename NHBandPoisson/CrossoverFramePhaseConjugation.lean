module

public import NHBandPoisson.CrossoverFrameChartActionRemainder

/-! Diagonal phases conjugate the shear and preserve the diagonal
letters in the logarithmic frame chart. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates k

def crossoverFramePhaseTwist (u : I → ℂ) (x : X) : X :=
  (x.1, fun p ↦ u p.1 * x.2 p * conj (u p.2.val))

theorem diagonal_phase_mul_adjoint (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1) :
    diagonal u * (diagonal u)ᴴ = (1 : M) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h : (fun i : I ↦ u i * conj (u i)) = (fun _ ↦ 1) := funext hu
  change diagonal (fun i : I ↦ u i * conj (u i)) = _
  rw [h, Matrix.diagonal_one]

theorem diagonal_phase_adjoint_mul (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1) :
    (diagonal u)ᴴ * diagonal u = (1 : M) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h : (fun i : I ↦ conj (u i) * u i) = (fun _ ↦ 1) :=
    funext (fun i ↦ (mul_comm _ _).trans (hu i))
  change diagonal (fun i : I ↦ conj (u i) * u i) = _
  rw [h, Matrix.diagonal_one]

def crossoverFramePhaseConjugation (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1) : M →+* M where
  toFun A := diagonal u * A * (diagonal u)ᴴ
  map_one' := by rw [Matrix.mul_one, diagonal_phase_mul_adjoint u hu]
  map_mul' A B := by
    change diagonal u * (A * B) * (diagonal u)ᴴ =
      (diagonal u * A * (diagonal u)ᴴ) * (diagonal u * B * (diagonal u)ᴴ)
    have h := diagonal_phase_adjoint_mul u hu
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((diagonal u)ᴴ) (diagonal u), h, Matrix.one_mul]
  map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]

theorem crossoverFramePhaseConjugation_smul (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1)
    (c : ℂ) (A : M) :
    crossoverFramePhaseConjugation u hu (c • A) = c • crossoverFramePhaseConjugation u hu A := by
  change diagonal u * (c • A) * (diagonal u)ᴴ = c • (diagonal u * A * (diagonal u)ᴴ)
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem crossoverFramePhaseConjugation_diagonal (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1)
    (v : I → ℂ) :
    crossoverFramePhaseConjugation u hu (diagonal v) = diagonal v := by
  change diagonal u * diagonal v * (diagonal u)ᴴ = diagonal v
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  change (u i * v i) * conj (u i) = v i
  calc
    _ = (u i * conj (u i)) * v i := by ring
    _ = _ := by rw [hu i, one_mul]

theorem crossoverFramePhaseConjugation_adjoint (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1)
    (A : M) :
    crossoverFramePhaseConjugation u hu Aᴴ = (crossoverFramePhaseConjugation u hu A)ᴴ := by
  change diagonal u * Aᴴ * (diagonal u)ᴴ = (diagonal u * A * (diagonal u)ᴴ)ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem crossoverFramePhaseConjugation_trace (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1)
    (A : M) :
    (crossoverFramePhaseConjugation u hu A).trace = A.trace := by
  change (diagonal u * A * (diagonal u)ᴴ).trace = A.trace
  rw [Matrix.trace_mul_comm (diagonal u * A), ← Matrix.mul_assoc,
    diagonal_phase_adjoint_mul u hu, Matrix.one_mul]

theorem ginibreFrameShear_phaseTwist (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1)
    (x : X) :
    ginibreFrameShear (crossoverFramePhaseTwist u x) =
      crossoverFramePhaseConjugation u hu (ginibreFrameShear x) := by
  ext i j
  change ginibreFrameShear (crossoverFramePhaseTwist u x) i j =
    (diagonal u * ginibreFrameShear x * (diagonal u)ᴴ) i j
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : j < i
  · simp only [ginibreFrameShear, crossoverFramePhaseTwist, Matrix.of_apply, dite_eq_left h,
      map_mul, star_star, starRingEnd_apply]
    change conj (u j) * conj (x.2 ⟨j, i, h⟩) * u i =
      u i * conj (x.2 ⟨j, i, h⟩) * conj (u j)
    ring
  · simp [ginibreFrameShear, h]

end NHBandPoisson
