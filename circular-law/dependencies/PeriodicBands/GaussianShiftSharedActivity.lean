module

public import PeriodicBands.GaussianShiftFourthRatio
public import PeriodicBands.NormalizedShiftProfileBounds

/-! # The Gaussian common-edge excess has total activity at most 2 n epsilon, uniformly in the spectral shift -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

def gaussianShiftFourthProfile {ι : Type*} (V D : Matrix ι ι ℝ) (τ : ℝ) : Matrix ι ι ℝ :=
  fun i j => gaussianShiftFourthRatio (V i j) (τ * D i j)

theorem gaussian_shift_fourth_profile_bounds {ι : Type*} (V D : Matrix ι ι ℝ)
    (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j) {τ : ℝ} (hτ : 0 ≤ τ) (i j : ι) :
    1 ≤ gaussianShiftFourthProfile V D τ i j ∧ gaussianShiftFourthProfile V D τ i j ≤ 3 :=
  ⟨gaussian_shift_fourth_ratio_lower (hV i j) (mul_nonneg hτ (hD i j)),
    gaussian_shift_fourth_ratio_upper (hV i j) (mul_nonneg hτ (hD i j))⟩

theorem gaussian_shift_normalized_excess_identity {ι : Type*} (V D : Matrix ι ι ℝ)
    (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j) {τ : ℝ} (hτ : 0 ≤ τ) (i j : ι) :
    (gaussianShiftFourthProfile V D τ i j - 1) * normalizedAddedProfile V D τ i j ^ 2 =
      (2 * V i j ^ 2 + 4 * τ * D i j * V i j) / (1 + τ) ^ 2 := by
  rw [normalized_added_profile_apply, div_pow, ← mul_div_assoc]
  have h := gaussian_shift_fourth_ratio_excess (hV i j) (mul_nonneg hτ (hD i j))
  dsimp only [gaussianShiftFourthProfile]
  rw [h]
  ring

theorem gaussian_shift_shared_activity_bound {ι : Type*} [Fintype ι]
    (V D : Matrix ι ι ℝ) (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j)
    (hVRow : ∀ i, (∑ j, V i j) ≤ 1) (hDRow : ∀ i, (∑ j, D i j) ≤ 1)
    {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hEntry : ∀ i j, V i j ≤ ε) :
    (∑ i, ∑ j, (gaussianShiftFourthProfile V D τ i j - 1) * normalizedAddedProfile V D τ i j ^ 2) ≤
      2 * Fintype.card ι * ε := by
  have hOne : 0 < 1 + τ := by linarith
  have hVTotal : (∑ i, ∑ j, V i j) ≤ (Fintype.card ι : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hVRow i)
  have hDTotal : (∑ i, ∑ j, D i j) ≤ (Fintype.card ι : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hDRow i)
  have hVV : (∑ i, ∑ j, V i j ^ 2) ≤ ε * Fintype.card ι := by
    calc
      _ ≤ ∑ i, ∑ j, ε * V i j := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
        nlinarith [mul_le_mul_of_nonneg_right (hEntry i j) (hV i j)]))
      _ = ε * ∑ i, ∑ j, V i j := by simp_rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hVTotal hε
  have hVD : (∑ i, ∑ j, D i j * V i j) ≤ ε * Fintype.card ι := by
    calc
      _ ≤ ∑ i, ∑ j, ε * D i j := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hEntry i j) (hD i j)))
      _ = ε * ∑ i, ∑ j, D i j := by simp_rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hDTotal hε
  simp_rw [gaussian_shift_normalized_excess_identity V D hV hD hτ]
  simp_rw [← Finset.sum_div]
  simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  apply (div_le_iff₀ (pow_pos hOne 2)).mpr
  have hVDτ := mul_le_mul_of_nonneg_left hVD (show 0 ≤ 4 * τ by positivity)
  have hExtra := mul_nonneg (show 0 ≤ ε * Fintype.card ι by positivity) (sq_nonneg τ)
  nlinarith

end PeriodicBands
