module

public import PeriodicBands.PivotSquareSampling
public import PeriodicBands.HalfSquareVarianceWeights
public import PeriodicBands.ComplexNoisePolynomialCutoff

/-! # The pivot exposure leaves the bottom noise with its exact normalized weights -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem complex_half_square_rescaled_weights {w s : ℕ} (hw : 0 < w) (hsw : s ≤ w)
    (hHalf : w ≤ 2 * s) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    (θ : Fin s → Fin s → ℂ) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) :
    ∀ i j, ‖(freshVarianceRatio w s : ℂ) * θ i j‖ ∈ Set.Icc (ell / 2) L := by
  have h := half_square_rescaled_weights hw hsw hHalf hell hL (fun i j => ‖θ i j‖) hθ
  intro i j
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ freshVarianceRatio w s from Real.sqrt_nonneg _)] using h i j

theorem complex_fresh_weight_rescaling_entry {w s : ℕ} (hw : 0 < w) (hs : 0 < s) (θ x : ℂ) :
    ((freshVarianceRatio w s : ℂ) * θ) * x / (Real.sqrt s : ℂ) =
      θ * x / (Real.sqrt w : ℂ) := by
  have hsRoot : (Real.sqrt (s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)).ne'
  have hwRoot : (Real.sqrt (w : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw)).ne'
  rw [freshVarianceRatio, Real.sqrt_div (Nat.cast_nonneg s)]
  push_cast
  field_simp

def orderedComplexPivotNoise {r s : ℕ} (w : ℕ)
    (θ x : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℂ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
  fun i j => θ i j * x i j / (Real.sqrt w : ℂ)

def complexPivotExposedNoise {r s : ℕ} (w : ℕ)
    (θ : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℂ)
    (outside : PivotSquareOutside ℂ r s) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
  orderedComplexPivotNoise w θ (assemblePivotSquare outside 0)

theorem complex_pivot_noise_fresh_square_decomposition {w r s : ℕ} (hw : 0 < w) (hs : 0 < s)
    (θ : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℂ)
    (outside : PivotSquareOutside ℂ r s) (fresh : Fin s → Fin s → ℂ) :
    orderedComplexPivotNoise w θ (assemblePivotSquare outside fresh) = complexPivotExposedNoise w θ outside +
      Matrix.fromBlocks 0 0 0
        (complexRectangularNoise (fun i j => (freshVarianceRatio w s : ℂ) * θ (Sum.inr i) (Sum.inr j)) fresh) := by
  ext i j
  cases i with
  | inl i =>
      cases j <;> simp [orderedComplexPivotNoise, complexPivotExposedNoise, assemblePivotSquare, Matrix.add_apply]
  | inr i =>
      cases j with
      | inl j => simp [orderedComplexPivotNoise, complexPivotExposedNoise, assemblePivotSquare, Matrix.add_apply]
      | inr j =>
          simp only [orderedComplexPivotNoise, complexPivotExposedNoise, assemblePivotSquare, Matrix.add_apply,
            Matrix.fromBlocks_apply₂₂, Pi.zero_apply, mul_zero, zero_div, Complex.ofReal_zero, zero_add,
            complexRectangularNoise]
          exact (complex_fresh_weight_rescaling_entry hw hs _ _).symm

theorem complex_pivot_exposed_noise_measurable {r s : ℕ} (w : ℕ)
    (θ : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℂ) :
    Measurable (complexPivotExposedNoise w θ) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  cases i with
  | inl i =>
      change Measurable (fun p : PivotSquareOutside ℂ r s =>
        θ (Sum.inl i) j * p.1 i j / (Real.sqrt w : ℂ))
      fun_prop
  | inr i =>
      cases j with
      | inl j =>
          change Measurable (fun p : PivotSquareOutside ℂ r s =>
            θ (Sum.inr i) (Sum.inl j) * p.2 i j / (Real.sqrt w : ℂ))
          fun_prop
      | inr j =>
          change Measurable (fun _ : PivotSquareOutside ℂ r s => θ (Sum.inr i) (Sum.inr j) * 0 / (Real.sqrt w : ℂ))
          exact measurable_const

end PeriodicBands
