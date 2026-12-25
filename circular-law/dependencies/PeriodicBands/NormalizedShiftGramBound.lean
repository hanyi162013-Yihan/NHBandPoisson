module

public import PeriodicBands.NormalizedShiftProfileBounds

/-! # Partial matching shifts keep the normalized alternating row kernel uniformly diffuse, without first moving the shift onto the diagonal -/

@[expose] public section
noncomputable section
open Matrix EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

theorem normalized_shift_distinct_row_gram_bound {ι : Type*} [Fintype ι]
    (V D : Matrix ι ι ℝ) (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j)
    (hVRow : ∀ i, (∑ j, V i j) ≤ 1) (hDRow : ∀ i, (∑ j, D i j) ≤ 1)
    {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hEntry : ∀ i j, V i j ≤ ε)
    {i j : ι} (hOrth : (∑ a, D i a * D j a) = 0) :
    (∑ a, normalizedAddedProfile V D τ i a * normalizedAddedProfile V D τ j a) ≤ ε := by
  have hOne : 0 < 1 + τ := by linarith
  have hVV : (∑ a, V i a * V j a) ≤ ε := by
    calc
      _ ≤ ∑ a, ε * V i a := Finset.sum_le_sum (fun a _ => by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hEntry j a) (hV i a))
      _ = ε * ∑ a, V i a := (Finset.mul_sum _ _ _).symm
      _ ≤ ε := by nlinarith [mul_le_mul_of_nonneg_left (hVRow i) hε]
  have hVD : (∑ a, V i a * D j a) ≤ ε := by
    calc
      _ ≤ ∑ a, ε * D j a := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hEntry i a) (hD j a))
      _ = ε * ∑ a, D j a := (Finset.mul_sum _ _ _).symm
      _ ≤ ε := by nlinarith [mul_le_mul_of_nonneg_left (hDRow j) hε]
  have hDV : (∑ a, D i a * V j a) ≤ ε := by
    calc
      _ ≤ ∑ a, ε * D i a := Finset.sum_le_sum (fun a _ => by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hEntry j a) (hD i a))
      _ = ε * ∑ a, D i a := (Finset.mul_sum _ _ _).symm
      _ ≤ ε := by nlinarith [mul_le_mul_of_nonneg_left (hDRow i) hε]
  have hAt (a : ι) : normalizedAddedProfile V D τ i a * normalizedAddedProfile V D τ j a =
      (V i a * V j a + τ * (V i a * D j a) + τ * (D i a * V j a) + τ ^ 2 * (D i a * D j a)) /
        (1 + τ) ^ 2 := by
    rw [normalized_added_profile_apply, normalized_added_profile_apply]
    field_simp
    <;> ring
  simp_rw [hAt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hOrth, mul_zero, add_zero]
  apply (div_le_iff₀ (pow_pos hOne 2)).mpr
  have hVDτ := mul_le_mul_of_nonneg_left hVD hτ
  have hDVτ := mul_le_mul_of_nonneg_left hDV hτ
  nlinarith [mul_nonneg hε (sq_nonneg τ)]

theorem normalized_shift_alternating_kernel_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V D : Matrix ι ι ℝ) (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j)
    (hVRow : ∀ i, (∑ j, V i j) ≤ 1) (hDRow : ∀ i, (∑ j, D i j) ≤ 1)
    {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hEntry : ∀ i j, V i j ≤ ε)
    (hOrth : ∀ i j, i ≠ j → (∑ a, D i a * D j a) = 0) (i j : ι) :
    alternatingRowKernel (normalizedAddedProfile V D τ) i j ≤ ε := by
  by_cases hij : i = j
  · simp only [alternatingRowKernel, hij, ite_true]
    exact hε
  · rw [alternatingRowKernel, if_neg hij]
    exact normalized_shift_distinct_row_gram_bound V D hV hD hVRow hDRow hε hτ hEntry (hOrth i j hij)

end PeriodicBands
