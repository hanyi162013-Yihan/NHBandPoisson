module

public import PeriodicBands.ComplexPivotFreshNoiseDecomposition
public import PeriodicBands.ComplexNoiseGraphTail
public import PeriodicBands.GraphVolumeCoordinateBasics

/-! # The exposed noise is the original independent array with the fresh weights erased -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def complexPivotTouchingWeights {N r s : ℕ} (rows cols : (Fin r ⊕ Fin s) ≃ Fin N)
    (θ : Fin N → Fin N → ℂ) (i j : Fin N) : ℂ :=
  match rows.symm i, cols.symm j with
  | Sum.inr _, Sum.inr _ => 0
  | _, _ => θ i j

def complexPivotOutsideLaw {N r s : ℕ} (laws : Fin N → Fin N → CenteredUnitLaw)
    (rows cols : (Fin r ⊕ Fin s) ≃ Fin N) : Measure (PivotSquareOutside ℂ r s) :=
  (Measure.pi (fun i : Fin r => Measure.pi (fun j => (laws (rows (Sum.inl i)) (cols j)).law))).prod
    (Measure.pi (fun i : Fin s => Measure.pi (fun j : Fin r => (laws (rows (Sum.inr i)) (cols (Sum.inl j))).law)))

instance complexPivotOutsideLaw_isProbabilityMeasure {N r s : ℕ}
    (laws : Fin N → Fin N → CenteredUnitLaw) (rows cols : (Fin r ⊕ Fin s) ≃ Fin N) :
    IsProbabilityMeasure (complexPivotOutsideLaw laws rows cols) := by
  unfold complexPivotOutsideLaw
  infer_instance

theorem complex_pivot_outside_readout_measurePreserving {N r s : ℕ}
    (laws : Fin N → Fin N → CenteredUnitLaw) (rows cols : (Fin r ⊕ Fin s) ≃ Fin N) :
    MeasurePreserving (fun x : Fin N → Fin N → ℂ =>
      (splitPivotSquare (fun i j => x (rows i) (cols j))).1)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))
      (complexPivotOutsideLaw laws rows cols) := by
  exact measurePreserving_fst.comp
    (ordered_pivot_square_measurePreserving (fun i j => (laws i j).law) rows cols)

theorem masked_complex_noise_eq_pivot_exposure {N r s : ℕ}
    (rows cols : (Fin r ⊕ Fin s) ≃ Fin N) (θ x : Fin N → Fin N → ℂ) :
    (complexRectangularNoise (complexPivotTouchingWeights rows cols θ) x).submatrix rows cols =
      complexPivotExposedNoise N (fun i j => θ (rows i) (cols j))
        (splitPivotSquare (fun i j => x (rows i) (cols j))).1 := by
  ext i j
  cases i <;> cases j <;>
    simp [complexRectangularNoise, complexPivotTouchingWeights, complexPivotExposedNoise, orderedComplexPivotNoise,
      assemblePivotSquare, splitPivotSquare, Matrix.submatrix_apply]

theorem complex_pivot_touching_weights_square_bound {N r s : ℕ}
    (rows cols : (Fin r ⊕ Fin s) ≃ Fin N) (θ : Fin N → Fin N → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, ‖θ i j‖ ^ 2 ≤ B) :
    ∀ i j, ‖complexPivotTouchingWeights rows cols θ i j‖ ^ 2 ≤ B := by
  intro i j
  unfold complexPivotTouchingWeights
  cases rows.symm i <;> cases cols.symm j <;> simp only
  · exact hθ i j
  · exact hθ i j
  · exact hθ i j
  · simpa only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hB

theorem complex_pivot_touching_weights_row_budget {N r s : ℕ} (hN : 0 < N)
    (rows cols : (Fin r ⊕ Fin s) ≃ Fin N) (θ : Fin N → Fin N → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, ‖θ i j‖ ^ 2 ≤ B) :
    ∀ i, (∑ j, ‖complexPivotTouchingWeights rows cols θ i j‖ ^ 2 / N) ≤ B := by
  intro i
  have hNReal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    div_le_div_of_nonneg_right (complex_pivot_touching_weights_square_bound rows cols θ hB hθ i j) hNReal.le)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  have hCancel : (N : ℝ) * (B / N) = B := by field_simp
  exact hSum.trans_eq hCancel

end PeriodicBands
