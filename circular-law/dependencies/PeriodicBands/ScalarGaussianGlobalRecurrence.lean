module

public import PeriodicBands.ScalarGlobalGaussianSampling
public import PeriodicBands.ScalarRecurrenceVariance
public import PeriodicBands.GaussianAffineRealMoments

/-! # The literal recurrence matrix of physical Gaussian windows is an affine matrix in the global independent column variables -/

@[expose] public section
noncomputable section
open Matrix EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

def scalarGaussianCenterColumn {w n : ℕ} (i : Fin n) : Fin (n + 2 * w) := ⟨i.val + w, by omega⟩

theorem scalar_gaussian_center_column_injective (w n : ℕ) :
    Function.Injective (scalarGaussianCenterColumn (w := w) (n := n)) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change i.val + w = j.val + w at hv
  omega

theorem scalar_gaussian_global_recurrence_entry {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (x : Fin n → Fin (n + 2 * w) → ℝ)
    (i : Fin n) (p : Fin (n + 2 * w)) :
    scalarFiniteRecurrenceMatrix (originalRectangularNoise θ (scalarGaussianPhysicalReadout x)) z i
        (finCongr (Nat.add_comm n (2 * w)) p) =
      (if scalarGaussianCenterColumn i = p then -z else 0) +
        scalarRecurrenceNoiseCoefficient θ i p * (x i p : ℂ) := by
  have hCenter : p.val = i.val + w ↔ scalarGaussianCenterColumn i = p := by
    simp only [Fin.ext_iff, scalarGaussianCenterColumn]
    omega
  unfold scalarFiniteRecurrenceMatrix
  simp only [finCongr_apply, Fin.val_cast, hCenter]
  by_cases hWindow : i.val ≤ p.val ∧ p.val ≤ i.val + 2 * w
  · have hColumn : scalarGaussianWindowColumn i (⟨p.val - i.val, by omega⟩ : Fin (2 * w + 1)) = p := by
      apply Fin.ext
      change i.val + (p.val - i.val) = p.val
      omega
    rw [scalarFiniteWindowCoefficient, scalarRecurrenceNoiseCoefficient, dif_pos hWindow, dif_pos hWindow]
    simp only [originalRectangularNoise,
      scalarGaussianPhysicalReadout, hColumn, scalarRecurrenceNoiseCoefficient,
      Complex.ofReal_mul, Complex.ofReal_div, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    split_ifs <;> ring
  · rw [scalarFiniteWindowCoefficient, scalarRecurrenceNoiseCoefficient, dif_neg hWindow, dif_neg hWindow]
    simp only [zero_mul]
    split_ifs <;> simp

theorem scalar_gaussian_global_retained_phase {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (x : Fin n → Fin (n + 2 * w) → ℝ)
    (columns : Fin n → Fin (n + 2 * w)) :
    ((scalarFiniteRecurrenceMatrix (originalRectangularNoise θ (scalarGaussianPhysicalReadout x)) z).submatrix id
      (fun j => finCongr (Nat.add_comm n (2 * w)) (columns j))).det =
    independentPhaseValue (determinantPhases (Fin n))
      (singleShiftAffineFamily (matchingGaussianShift scalarGaussianCenterColumn columns z)
        ((scalarRecurrenceNoiseCoefficient θ).submatrix id columns))
      (gaussianRealComplexArray (fun i j => x i (columns j))) := by
  rw [independentPhaseValue, determinantPhases_sum]
  congr 1
  ext i j
  exact scalar_gaussian_global_recurrence_entry θ z x i (columns j)

end PeriodicBands
