module

public import NHBandPoisson.SphericalCoordinateMixedMoments

/-! Exact second and joint fourth moments of the complex spherical
coordinates, expressed directly under the normalized direction law. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem ae_norm_kernelSphere_coordinate_le_one {I : Type*} [Fintype I] [Nonempty I] :
    ∀ᵐ z ∂kernelSphereLaw I, ∀ i, ‖z i‖ ≤ 1 := by
  filter_upwards [ae_kernelSphereLaw_length_eq_one (I := I)] with z hz i
  have h : ‖z i‖ ^ 2 ≤ directionLengthSq z :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)
  rw [hz] at h
  nlinarith [norm_nonneg (z i)]

theorem integral_kernelSphere_coordinate_sq (n : ℕ) (i : Fin (n + 1)) :
    (∫ z, ‖z i‖ ^ 2 ∂kernelSphereLaw (Fin (n + 1))) = 1 / (n + 1 : ℝ) := by
  have hm : Measurable (fun u : Fin (n + 1) → ℝ ↦ u i) := measurable_pi_apply i
  have h := integral_sphericalCoordinateShareLaw_pow n 1 i
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
  change (∫ u, u i ∂(kernelSphereLaw (Fin (n + 1))).map squaredDirectionShares) = _ at h
  rw [integral_map measurable_squaredDirectionShares.aemeasurable hm.aestronglyMeasurable] at h
  change (∫ z, ‖z i‖ ^ 2 ∂kernelSphereLaw (Fin (n + 1))) = _ at h
  rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem integral_kernelSphere_coordinate_sq_mul_sq (n : ℕ) (i j : Fin (n + 1)) :
    (∫ z, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 ∂kernelSphereLaw (Fin (n + 1))) =
      (if i = j then 2 else 1) / ((n + 1 : ℝ) * (n + 2)) := by
  have hm : Measurable (fun u : Fin (n + 1) → ℝ ↦ u i * u j) := (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hInt : (∫ z, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 ∂kernelSphereLaw (Fin (n + 1))) =
      ∫ u, u i * u j ∂sphericalCoordinateShareLaw (n + 1) := by
    symm
    exact integral_map measurable_squaredDirectionShares.aemeasurable hm.aestronglyMeasurable
  rw [hInt]
  have hDen : ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * ((n + 1 : ℝ) * (n.factorial : ℝ)) := by
    calc
      _ = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (n + 1)
      _ = _ := by
        rw [show (n + 1).factorial = (n + 1) * n.factorial from Nat.factorial_succ n]
        push_cast
        rfl
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (n + 2 : ℝ) ≠ 0 := by positivity
  have hRatio : (n.factorial : ℝ) / ((n + 2).factorial : ℝ) = 1 / ((n + 1 : ℝ) * (n + 2)) := by
    rw [hDen]
    field_simp
  by_cases hij : i = j
  · subst j
    calc
      (∫ u, u i * u i ∂sphericalCoordinateShareLaw (n + 1)) =
          ∫ u, (u i) ^ 2 ∂sphericalCoordinateShareLaw (n + 1) :=
        integral_congr_ae (ae_of_all _ fun u ↦ (pow_two (u i)).symm)
      _ = _ := by
        rw [integral_sphericalCoordinateShareLaw_pow, hRatio]
        simp only [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial], ite_true, div_eq_mul_inv, one_mul]
  · have h := integral_sphericalCoordinateShareLaw_pow_mul_pow n 1 1 hij
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
    rw [h, show n + (1 + 1) = n + 2 by omega, hRatio, ite_eq_right hij]

end NHBandPoisson
