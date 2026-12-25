module

public import PeriodicBands.PastHistoryLargeNormal
public import PeriodicBands.PhysicalOriginalRow
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # The actual noise and deformation in a physical past history -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def physicalPastNoise {w : ℕ} (n : ℕ) (θ : ℕ → Fin w → ℝ) (x : Fin n → Fin w → ℝ) :
    Matrix (Fin w) (Fin w) ℂ := fun i j =>
  if hi : i.val < n then ((θ i.val j * x ⟨i.val, hi⟩ j / Real.sqrt w : ℝ) : ℂ) else 0

def matrixRowSequence {w : ℕ} (D : Matrix (Fin w) (Fin w) ℂ) (n : ℕ) (j : Fin w) : ℂ :=
  if hn : n < w then D ⟨n, hn⟩ j else 0

theorem matrixRowSequence_apply {w : ℕ} (D : Matrix (Fin w) (Fin w) ℂ) (i : Fin w) (j : Fin w) :
    matrixRowSequence D i.val j = D i j := by simp [matrixRowSequence, i.isLt]

theorem padded_physical_history_eq_noise_add_deformation {w n : ℕ} (hw : 0 < w)
    (θ : ℕ → Fin w → ℝ) (D : Matrix (Fin w) (Fin w) ℂ) (x : Fin n → Fin w → ℝ) :
    paddedHistoryMatrix (fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m)) n x =
      physicalPastNoise n θ x + pastRowMask n D := by
  ext i j
  by_cases hi : i.val < n
  · simp only [paddedHistoryMatrix, hi, dite_true, Matrix.add_apply, physicalPastNoise,
      pastRowMask, ite_true]
    rw [physicalOriginalRow_apply (by exact_mod_cast hw), matrixRowSequence_apply]
  · simp [paddedHistoryMatrix, physicalPastNoise, pastRowMask, hi]

theorem physicalPastNoise_continuous {w : ℕ} (n : ℕ) (θ : ℕ → Fin w → ℝ) :
    Continuous (physicalPastNoise (w := w) n θ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hi : i.val < n
  · simp only [physicalPastNoise, hi, dite_true]
    fun_prop
  · simp only [physicalPastNoise, hi, dite_false]
    exact continuous_const

theorem paddedHistoryMatrix_measurable {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (hRow : ∀ n, Measurable (row n)) (n : ℕ) :
    Measurable (paddedHistoryMatrix row n) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  by_cases hi : i.val < n
  · simp only [paddedHistoryMatrix, hi, dite_true]
    exact (PiLp.continuous_apply 2 _ j).measurable.comp ((hRow i.val).comp (measurable_pi_apply _))
  · simp only [paddedHistoryMatrix, hi, dite_false]
    exact measurable_const

end PeriodicBands
