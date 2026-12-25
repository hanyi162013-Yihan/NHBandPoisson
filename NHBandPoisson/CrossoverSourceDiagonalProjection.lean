module

public import NHBandPoisson.CrossoverSourceProjectedQuadratic
public import NHBandPoisson.CrossoverDriverDiagonalMean

/-! Subtracting the site means of the positive logarithmic diagonals
changes a conjugated subarc product only by terms carrying one or two
copies of the removed diagonal. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k L : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "Y" => Fin L → HermitianMatrixCoordinates k

def crossoverSourceDiagonalMean (y : Y) : M :=
  Matrix.diagonal fun a ↦ ((∑ j, (y j).1 a) / (L : ℝ) : ℝ)

theorem hermitianMatrixOfCoordinates_subtractDiagonalMean (y : Y) (i : Fin L) :
    hermitianMatrixOfCoordinates (crossoverFrameSubtractDiagonalMean y i) =
      hermitianMatrixOfCoordinates (y i) - crossoverSourceDiagonalMean y := by
  ext a b
  rw [Matrix.sub_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [hermitianMatrixOfCoordinates_above _ h, hermitianMatrixOfCoordinates_above _ h]
    simp [crossoverFrameSubtractDiagonalMean, crossoverSourceDiagonalMean, h.ne]
  · simp [crossoverFrameSubtractDiagonalMean, crossoverSourceDiagonalMean]
  · rw [hermitianMatrixOfCoordinates_below _ h, hermitianMatrixOfCoordinates_below _ h]
    simp [crossoverFrameSubtractDiagonalMean, crossoverSourceDiagonalMean, h.ne']

theorem norm_crossoverSource_diagonalProjection_subarcProducts_le
    (S : Finset (Fin L)) (H G : Fin L → M) (y : Y) (p q : Fin L → Fin L)
    {B : ℝ} (hB : 0 ≤ B) (hH : ∀ i ∈ S, ‖H i‖ ≤ B) (hG : ∀ i ∈ S, ‖G i‖ ≤ B) :
    let A (i : Fin L) := hermitianMatrixOfCoordinates (y i)
    let A' (i : Fin L) := hermitianMatrixOfCoordinates (crossoverFrameSubtractDiagonalMean y i)
    let D := crossoverSourceDiagonalMean y
    ‖(∑ i ∈ S, H i * (A' (p i) * A' (q i)) * G i) -
      (∑ i ∈ S, H i * (A (p i) * A (q i)) * G i)‖ ≤
      B^2 * ‖D‖ * (∑ i ∈ S, (‖A (p i)‖ + ‖A (q i)‖ + ‖D‖)) := by
  intro A A' D
  have hA (i : Fin L) : A' i = A i - D := hermitianMatrixOfCoordinates_subtractDiagonalMean y i
  have hLocal (i : Fin L) (hi : i ∈ S) :
      ‖H i * (A' (p i) * A' (q i)) * G i - H i * (A (p i) * A (q i)) * G i‖ ≤
        (B^2 * ‖D‖) * (‖A (p i)‖ + ‖A (q i)‖ + ‖D‖) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hA, hA]
    let E := (A (p i) - D) * (A (q i) - D) - A (p i) * A (q i)
    have hE : E = -(D * A (q i)) - A (p i) * D + D * D := by unfold E; noncomm_ring
    have hEN : ‖E‖ ≤ ‖D‖ * (‖A (p i)‖ + ‖A (q i)‖ + ‖D‖) := by
      rw [hE]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      rw [norm_neg]
      exact (add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (norm_mul_le _ _)).trans_eq
        (by ring)
    change ‖H i * E * G i‖ ≤ _
    calc
      _ ≤ ‖H i‖ * ‖E‖ * ‖G i‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ B * (‖D‖ * (‖A (p i)‖ + ‖A (q i)‖ + ‖D‖)) * B := by
        have hHi := hH i hi
        have hGi := hG i hi
        gcongr
      _ = _ := by ring
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hLocal)

end NHBandPoisson
