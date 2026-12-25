module

public import PeriodicBands.PivotSquareSampling
public import PeriodicBands.HalfSquareVarianceWeights

/-! # The pivot exposure leaves the bottom noise with its exact normalized weights -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def orderedPivotNoise {r s : ℕ} (w : ℕ)
    (θ x : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℝ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
  fun i j => ((θ i j * x i j / Real.sqrt w : ℝ) : ℂ)

def pivotExposedNoise {r s : ℕ} (w : ℕ)
    (θ : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℝ)
    (outside : PivotSquareOutside ℝ r s) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
  orderedPivotNoise w θ (assemblePivotSquare outside 0)

theorem pivot_noise_fresh_square_decomposition {w r s : ℕ} (hw : 0 < w) (hs : 0 < s)
    (θ : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℝ)
    (outside : PivotSquareOutside ℝ r s) (fresh : Fin s → Fin s → ℝ) :
    orderedPivotNoise w θ (assemblePivotSquare outside fresh) = pivotExposedNoise w θ outside +
      Matrix.fromBlocks 0 0 0
        (originalRectangularNoise (fun i j => freshVarianceRatio w s * θ (Sum.inr i) (Sum.inr j)) fresh) := by
  ext i j
  cases i with
  | inl i =>
      cases j <;> simp [orderedPivotNoise, pivotExposedNoise, assemblePivotSquare, Matrix.add_apply]
  | inr i =>
      cases j with
      | inl j => simp [orderedPivotNoise, pivotExposedNoise, assemblePivotSquare, Matrix.add_apply]
      | inr j =>
          simp only [orderedPivotNoise, pivotExposedNoise, assemblePivotSquare, Matrix.add_apply,
            Matrix.fromBlocks_apply₂₂, Pi.zero_apply, mul_zero, zero_div, Complex.ofReal_zero, zero_add,
            originalRectangularNoise]
          exact congrArg Complex.ofReal (fresh_weight_rescaling_entry hw hs _ _).symm

theorem pivot_exposed_noise_measurable {r s : ℕ} (w : ℕ)
    (θ : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℝ) :
    Measurable (pivotExposedNoise w θ) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  cases i with
  | inl i =>
      change Measurable (fun p : PivotSquareOutside ℝ r s =>
        ((θ (Sum.inl i) j * p.1 i j / Real.sqrt w : ℝ) : ℂ))
      fun_prop
  | inr i =>
      cases j with
      | inl j =>
          change Measurable (fun p : PivotSquareOutside ℝ r s =>
            ((θ (Sum.inr i) (Sum.inl j) * p.2 i j / Real.sqrt w : ℝ) : ℂ))
          fun_prop
      | inr j =>
          change Measurable (fun _ : PivotSquareOutside ℝ r s => ((θ (Sum.inr i) (Sum.inr j) * 0 / Real.sqrt w : ℝ) : ℂ))
          exact measurable_const

end PeriodicBands
