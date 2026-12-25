module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul

/-! A fourth power continued by its tangent controls clipped fourth
powers after a linear map with bounded absolute row and column sums. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

def clippedFourthPowerEnvelope (T x : ℝ) : ℝ :=
  let r := min |x| T
  4 * r ^ 3 * |x| - 3 * r ^ 4

theorem clippedFourthPowerEnvelope_nonneg {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    0 ≤ clippedFourthPowerEnvelope T x := by
  let r := min |x| T
  have hr : 0 ≤ r := le_min (abs_nonneg _) hT
  have hx : r ≤ |x| := min_le_left _ _
  change 0 ≤ 4 * r ^ 3 * |x| - 3 * r ^ 4
  have h := mul_le_mul_of_nonneg_left hx (pow_nonneg hr 3)
  nlinarith only [h, pow_nonneg hr 4]

private theorem fourthPower_tangent_le {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    4 * r ^ 3 * u - 3 * r ^ 4 ≤ u ^ 4 := by
  have hz : 0 ≤ (u - r) ^ 2 * (u ^ 2 + 2 * u * r + 3 * r ^ 2) := by positivity
  nlinarith only [hz]

theorem clippedFourthPowerEnvelope_le_fourthPower {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    clippedFourthPowerEnvelope T x ≤ x ^ 4 := by
  change 4 * (min |x| T) ^ 3 * |x| - 3 * (min |x| T) ^ 4 ≤ _
  exact (fourthPower_tangent_le (le_min (abs_nonneg _) hT) (abs_nonneg x)).trans_eq (by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul])

theorem clippedFourthPowerEnvelope_le_linear {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    clippedFourthPowerEnvelope T x ≤ 4 * T ^ 3 * |x| := by
  let r := min |x| T
  have hr : 0 ≤ r := le_min (abs_nonneg _) hT
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (min_le_right |x| T) 3) (by norm_num : (0 : ℝ) ≤ 4))
    (abs_nonneg x)
  exact (sub_le_self _ (by positivity : 0 ≤ 3 * r ^ 4)).trans h

theorem fourthPower_tangent_le_clippedFourthPowerEnvelope {T r : ℝ} (hr : 0 ≤ r) (hRT : r ≤ T) (x : ℝ) :
    4 * r ^ 3 * |x| - 3 * r ^ 4 ≤ clippedFourthPowerEnvelope T x := by
  unfold clippedFourthPowerEnvelope
  by_cases hx : |x| ≤ T
  · rw [min_eq_left hx]
    calc
      _ ≤ |x| ^ 4 := fourthPower_tangent_le hr (abs_nonneg _)
      _ = _ := by ring
  · have hTx : T ≤ |x| := (lt_of_not_ge hx).le
    rw [min_eq_right hTx]
    have hA := fourthPower_tangent_le hr (hr.trans hRT)
    have hB := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hRT 3) (sub_nonneg.mpr hTx)
    nlinarith only [hA, hB]

theorem continuous_clippedFourthPowerEnvelope (T : ℝ) : Continuous (clippedFourthPowerEnvelope T) := by
  unfold clippedFourthPowerEnvelope
  fun_prop

theorem sum_clippedFourthPower_mulVec_le {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ)
    {K L T : ℝ} (hK : 0 < K) (hT : 0 ≤ T)
    (hRow : ∀ i, ∑ j, |A i j| ≤ K) (hCol : ∀ j, ∑ i, |A i j| ≤ L) (z : J → ℝ) :
    (∑ i, (min |(A *ᵥ z) i| T) ^ 4) ≤
      (L / K) * ∑ j, clippedFourthPowerEnvelope T (K * z j) := by
  let w (i : I) (j : J) := |A i j| / K
  let S (j : J) := clippedFourthPowerEnvelope T (K * z j)
  let r (i : I) := min |(A *ᵥ z) i| T
  have hr (i : I) : 0 ≤ r i := le_min (abs_nonneg _) hT
  have hw (i : I) (j : J) : 0 ≤ w i j := div_nonneg (abs_nonneg _) hK.le
  have hW (i : I) : ∑ j, w i j ≤ 1 := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
    exact (div_le_one hK).mpr (hRow i)
  have hY (i : I) : r i ≤ ∑ j, w i j * |K * z j| := by
    refine (min_le_left _ _).trans ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul, abs_mul, abs_of_pos hK]
    unfold w
    field_simp [hK.ne']
  have hBound (i : I) : r i ^ 4 ≤ ∑ j, w i j * S j := by
    have hR := mul_le_mul_of_nonneg_left (hY i) (by positivity : 0 ≤ 4 * r i ^ 3)
    have hR' := mul_le_mul_of_nonneg_left (hW i) (by positivity : 0 ≤ 3 * r i ^ 4)
    calc
      _ ≤ 4 * r i ^ 3 * (∑ j, w i j * |K * z j|) - 3 * r i ^ 4 * (∑ j, w i j) := by
        nlinarith only [hR, hR']
      _ = ∑ j, w i j * (4 * r i ^ 3 * |K * z j| - 3 * r i ^ 4) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (fourthPower_tangent_le_clippedFourthPowerEnvelope (hr i) (min_le_right _ _) _) (hw i j)
  calc
    _ ≤ ∑ i, ∑ j, w i j * S j := Finset.sum_le_sum fun i _ ↦ hBound i
    _ = ∑ j, (∑ i, w i j) * S j := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      refine mul_le_mul_of_nonneg_right ?_ (clippedFourthPowerEnvelope_nonneg hT _)
      simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
      exact div_le_div_of_nonneg_right (hCol j) hK.le

end NHBandPoisson
