module

public import PeriodicBands.OriginalNoisePolynomialCutoff
public import PeriodicBands.SingularHilbertSchmidtQuantile
public import PeriodicBands.SingularValueCompositionBounds

/-! # Actual shifted original matrices have the required energy budget

Only the finite second moments of the original entries and the bounded
operator norm of the deterministic mean are used.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem complex_norm_add_square_bound (z d : ℂ) :
    ‖z + d‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖d‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (z + d)) (norm_add_le z d) 2
  nlinarith [sq_nonneg (‖z‖ - ‖d‖)]

theorem matrix_entry_energy_shift_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A D : Matrix ι κ ℂ) :
    (∑ i, ∑ j, ‖(A + D) i j‖ ^ 2) ≤
      2 * (∑ i, ∑ j, ‖A i j‖ ^ 2) + 2 * (∑ i, ∑ j, ‖D i j‖ ^ 2) := by
  calc
    _ ≤ ∑ i, ∑ j, (2 * ‖A i j‖ ^ 2 + 2 * ‖D i j‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => complex_norm_add_square_bound _ _))
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem matrix_entry_energy_le_operator_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ (Fintype.card κ : ℝ) * ‖A‖ ^ 2 := by
  rw [← matrix_singular_square_sum]
  calc
    _ ≤ ∑ _i : Fin (Fintype.card κ), ‖A‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg i)
        (singular_value_le_operator_norm A.toEuclideanLin i) 2
    _ = _ := by simp

theorem original_shifted_entry_square_integrable {m w : ℕ}
    (laws : Fin m → Fin w → RealEntryLaw) (θ : Fin m → Fin w → ℝ)
    (D : Matrix (Fin m) (Fin w) ℂ) (i : Fin m) (j : Fin w) :
    Integrable (fun x => ‖(originalRectangularNoise θ x + D) i j‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  let ν := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  have hBound : Integrable (fun x => 2 * ‖originalRectangularNoise θ x i j‖ ^ 2 + 2 * ‖D i j‖ ^ 2) ν :=
    ((original_noise_entry_square_integrable laws θ i j).const_mul 2).add (integrable_const _)
  have hCont : Continuous (fun x => ‖(originalRectangularNoise θ x + D) i j‖ ^ 2) := by
    unfold originalRectangularNoise
    fun_prop
  apply hBound.mono' hCont.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact complex_norm_add_square_bound _ _

theorem original_shifted_energy_integrable {m w : ℕ}
    (laws : Fin m → Fin w → RealEntryLaw) (θ : Fin m → Fin w → ℝ)
    (D : Matrix (Fin m) (Fin w) ℂ) :
    Integrable (fun x => ∑ i, ∑ j, ‖(originalRectangularNoise θ x + D) i j‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) :=
  integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => original_shifted_entry_square_integrable laws θ D i j))

theorem original_shifted_energy_expectation_of_total_variance {m w : ℕ}
    (laws : Fin m → Fin w → RealEntryLaw) (θ : Fin m → Fin w → ℝ)
    (D : Matrix (Fin m) (Fin w) ℂ) {V C : ℝ}
    (hVariance : (∑ i, ∑ j, θ i j ^ 2 / w) ≤ V) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, (∑ i, ∑ j, ‖(originalRectangularNoise θ x + D) i j‖ ^ 2)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤
        2 * V + 2 * (w : ℝ) * C ^ 2 := by
  let ν := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  have hNoise : Integrable (fun x => ∑ i, ∑ j, ‖originalRectangularNoise θ x i j‖ ^ 2) ν :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => original_noise_entry_square_integrable laws θ i j))
  have hIntBound := (hNoise.const_mul 2).add (integrable_const (2 * (∑ i, ∑ j, ‖D i j‖ ^ 2)))
  have h := integral_mono (original_shifted_energy_integrable laws θ D) hIntBound
    (fun x => matrix_entry_energy_shift_bound (originalRectangularNoise θ x) D)
  change (∫ x, (∑ i, ∑ j, ‖(originalRectangularNoise θ x + D) i j‖ ^ 2) ∂ν) ≤
    ∫ x, (2 * (∑ i, ∑ j, ‖originalRectangularNoise θ x i j‖ ^ 2) +
      2 * (∑ i, ∑ j, ‖D i j‖ ^ 2)) ∂ν at h
  rw [integral_add (hNoise.const_mul 2) (integrable_const _), integral_const_mul] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  have hMean := (matrix_entry_energy_le_operator_norm D).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg D) hD 2) (Nat.cast_nonneg _))
  simp only [Fintype.card_fin] at hMean
  have hNoiseMean := (original_noise_energy_expectation laws θ).trans_le hVariance
  nlinarith

theorem original_shifted_energy_expectation_bound {m w : ℕ} (hw : 0 < w)
    (laws : Fin m → Fin w → RealEntryLaw) (θ : Fin m → Fin w → ℝ)
    (D : Matrix (Fin m) (Fin w) ℂ) {B C : ℝ}
    (hθ : ∀ i j, θ i j ^ 2 ≤ B) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, (∑ i, ∑ j, ‖(originalRectangularNoise θ x + D) i j‖ ^ 2)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤
        2 * (m : ℝ) * B + 2 * (w : ℝ) * C ^ 2 := by
  have hVariance : (∑ i, ∑ j, θ i j ^ 2 / w) ≤ (m : ℝ) * B := by
    rw [← original_noise_energy_expectation laws θ]
    exact original_noise_energy_expectation_bound hw laws θ hθ
  simpa only [mul_assoc] using
    original_shifted_energy_expectation_of_total_variance laws θ D hVariance hC hD

end PeriodicBands
