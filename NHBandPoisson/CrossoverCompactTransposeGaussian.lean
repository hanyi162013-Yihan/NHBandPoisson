module

public import NHBandPoisson.CrossoverCompactFrobeniusCoordinates
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Transposition of a standard Hermitian Frobenius Gaussian negates
its imaginary coordinates and preserves the standard vector law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "V" => (Fin k×Fin k→ℝ)

def crossoverCompactTransposeCoordinates (x : V) : V :=
  fun p ↦ if p.2<p.1 then -x p else x p

theorem crossoverCompactFrobeniusCoordinates_transpose (x : V) :
    crossoverCompactFrobeniusCoordinates k (crossoverCompactTransposeCoordinates x)=
      (crossoverCompactFrobeniusCoordinates k x)ᵀ := by
  let y (p : Fin k×Fin k) := crossoverCompactFrobeniusWeight p*x p
  have hCoord : (fun p ↦ crossoverCompactFrobeniusWeight p*crossoverCompactTransposeCoordinates x p)=
      crossoverCompactTransposeCoordinates y := by
    funext p
    unfold crossoverCompactTransposeCoordinates y
    split_ifs <;> simp
  rw [crossoverCompactFrobeniusCoordinates_apply,crossoverCompactFrobeniusCoordinates_apply,hCoord]
  ext i j
  change ginibreHermitianRealCoordinates (crossoverCompactTransposeCoordinates y) i j=
    ginibreHermitianRealCoordinates y j i
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ginibreHermitianRealCoordinates,ginibreHermitianRealCoordinates,
      hermitianMatrixOfCoordinates_above _ h,hermitianMatrixOfCoordinates_below _ h]
    simp [crossoverCompactTransposeCoordinates,h,not_lt_of_gt h,Complex.conj_I]
  · simp [ginibreHermitianRealCoordinates,hermitianMatrixOfCoordinates_diag,crossoverCompactTransposeCoordinates]
  · rw [ginibreHermitianRealCoordinates,ginibreHermitianRealCoordinates,
      hermitianMatrixOfCoordinates_below _ h,hermitianMatrixOfCoordinates_above _ h]
    simp [crossoverCompactTransposeCoordinates,h,not_lt_of_gt h,Complex.conj_I]

theorem measurePreserving_crossoverCompactTransposeCoordinates (k : ℕ) :
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
    MeasurePreserving (@crossoverCompactTransposeCoordinates k) γ γ := by
  intro γ
  let f (p : Fin k×Fin k) (x : ℝ) := if p.2<p.1 then -x else x
  have hf (p : Fin k×Fin k) : MeasurePreserving (f p) (gaussianReal 0 1) (gaussianReal 0 1) := by
    unfold f
    split_ifs
    · exact ⟨measurable_neg,by rw [gaussianReal_map_neg,neg_zero]⟩
    · exact MeasurePreserving.id _
  exact measurePreserving_pi _ _ hf

end NHBandPoisson
