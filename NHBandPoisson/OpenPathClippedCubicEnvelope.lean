module

public import NHBandPoisson.OpenPathFlatClippedGaussianMoment

/-! The exact open Gaussian controls the exponential of the clipped
sum of local cubic errors. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

def openPathClippedCubicEnvelope {n : ℕ} (A L s T : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  (A / s) * (∑ i, (min |x i| T) ^ 3) + (L / s) * ∑ i, min |x i| T

theorem measurable_openPathClippedCubicEnvelope (n : ℕ) (A L s T : ℝ) :
    Measurable (openPathClippedCubicEnvelope (n := n) A L s T) := by
  unfold openPathClippedCubicEnvelope
  fun_prop

theorem openPathClippedCubicEnvelope_nonneg {n : ℕ} {A L s T : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hs : 0 < s) (hT : 0 ≤ T) (x : Fin (n + 1) → ℝ) :
    0 ≤ openPathClippedCubicEnvelope A L s T x := by
  have h (i : Fin (n + 1)) : 0 ≤ min |x i| T := le_min (abs_nonneg _) hT
  unfold openPathClippedCubicEnvelope
  exact add_nonneg (mul_nonneg (div_nonneg hA hs.le) (Finset.sum_nonneg fun i _ ↦ pow_nonneg (h i) _))
    (mul_nonneg (div_nonneg hL hs.le) (Finset.sum_nonneg fun i _ ↦ h i))

theorem openPathClippedCubicEnvelope_le {n : ℕ} {A L s T : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hs : 0 < s) (hT : 0 ≤ T) (x : Fin (n + 1) → ℝ) :
    openPathClippedCubicEnvelope A L s T x ≤ ((n + 1 : ℕ) : ℝ) * ((A / s) * T ^ 3 + (L / s) * T) := by
  have h (i : Fin (n + 1)) : 0 ≤ min |x i| T := le_min (abs_nonneg _) hT
  have h₃ : (∑ i : Fin (n + 1), (min |x i| T) ^ 3) ≤ ((n + 1 : ℕ) : ℝ) * T ^ 3 := by
    have h' := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ pow_le_pow_left₀ (h i) (min_le_right _ _) 3
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h'
  have h₁ : (∑ i : Fin (n + 1), min |x i| T) ≤ ((n + 1 : ℕ) : ℝ) * T := by
    have h' := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ min_le_right |x i| T
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h'
  exact (add_le_add (mul_le_mul_of_nonneg_left h₃ (div_nonneg hA hs.le))
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg hL hs.le))).trans_eq (by ring)

theorem abs_openPathClippedCubicEnvelope_sub_le {n : ℕ} {A L s T : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hs : 0 < s) (hT : 0 ≤ T) (x y : Fin (n + 1) → ℝ) :
    |openPathClippedCubicEnvelope A L s T x - openPathClippedCubicEnvelope A L s T y| ≤
      ((3 * A * T ^ 2 + L) / s) * ∑ i, |x i - y i| := by
  let U (x : Fin (n + 1) → ℝ) := ∑ i, (min |x i| T) ^ 3
  let V (x : Fin (n + 1) → ℝ) := ∑ i, min |x i| T
  let S := ∑ i, |x i - y i|
  have hU : |U x - U y| ≤ (3 * T ^ 2) * S := by
    unfold U S
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_min_abs_cube_sub_min_abs_cube_le hT (x i) (y i))
  have hV : |V x - V y| ≤ S := by
    unfold V S
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_min_abs_sub_min_abs_le T (x i) (y i))
  change |(A / s) * U x + (L / s) * V x - ((A / s) * U y + (L / s) * V y)| ≤ _
  rw [show (A / s) * U x + (L / s) * V x - ((A / s) * U y + (L / s) * V y) =
    (A / s) * (U x - U y) + (L / s) * (V x - V y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hA hs.le), abs_of_nonneg (div_nonneg hL hs.le)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hU (div_nonneg hA hs.le))
    (mul_le_mul_of_nonneg_left hV (div_nonneg hL hs.le))).trans_eq (by ring)

theorem exists_integral_exp_openPathClippedCubicEnvelope_le {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ K > (0 : ℝ), ∀ (n : ℕ) {A L s T : ℝ}
      (_hA : 0 ≤ A) (_hL : 0 ≤ L) (_hs : 0 < s) (_hT : 0 ≤ T),
      let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
      let M : ℝ := (n + 1 : ℕ)
      let D := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9)))
      (∫ x, Real.exp (openPathClippedCubicEnvelope A L s T x) ∂μ) ≤
        Real.exp ((M / s) * D * (6 * A + L) + M * (((3 * A * T ^ 2 + L) / s) * K) ^ 2) := by
  obtain ⟨K, hK, hE⟩ := exists_integral_exp_centered_openPathFlat_lipschitz_le hq hq'
  refine ⟨K, hK, ?_⟩
  intro n A L s T hA hL hs hT μ M D
  let X := Fin (n + 1) → ℝ
  let V := openPathClippedCubicEnvelope (n := n) A L s T
  let B := M * ((A / s) * T ^ 3 + (L / s) * T)
  let a := (3 * A * T ^ 2 + L) / s
  let b := ∫ x, V x ∂μ
  let μ₀ := openPathFlatQuadraticIncrementLaw q 1 n
  let _ : IsProbabilityMeasure μ₀ := by unfold μ₀ openPathFlatQuadraticIncrementLaw; infer_instance
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.toLp 2 X).symm.measurable.aemeasurable).mpr inferInstance
  have hV : Measurable V := measurable_openPathClippedCubicEnvelope _ _ _ _ _
  have hB (x : X) : |V x| ≤ B := by
    rw [abs_of_nonneg (openPathClippedCubicEnvelope_nonneg hA hL hs hT x)]
    exact openPathClippedCubicEnvelope_le hA hL hs hT x
  have hC := hE n (show 0 ≤ a by unfold a; positivity) hV hB (abs_openPathClippedCubicEnvelope_sub_le hA hL hs hT) 1
  change (∫ x, Real.exp (1 * (V x - b)) ∂μ) ≤ Real.exp (M * (1 : ℝ) ^ 2 * (a * K) ^ 2) at hC
  simp only [one_mul, one_pow, mul_one] at hC
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hI (j : ℕ) (i : Fin (n + 1)) : Integrable (fun x : X ↦ (min |x i| T) ^ j) μ := by
    apply integrable_of_measurable_abs_le (by fun_prop) (M := T ^ j)
    intro x
    have h : 0 ≤ min |x i| T := le_min (abs_nonneg _) hT
    rw [abs_of_nonneg (pow_nonneg h _)]
    exact pow_le_pow_left₀ h (min_le_right _ _) _
  have hI₁ (i : Fin (n + 1)) : Integrable (fun x : X ↦ min |x i| T) μ := by
    simpa only [pow_one] using hI 1 i
  have hM₃ : (∫ x : X, ∑ i, (min |x i| T) ^ 3 ∂μ) ≤ M * (6 * D) := by
    rw [integral_finsetSum _ (fun i _ ↦ hI 3 i)]
    have h (i : Fin (n + 1)) : (∫ x : X, (min |x i| T) ^ 3 ∂μ) ≤ 6 * D := by
      have h := integral_openPathFlat_clippedAbs_pow_le hq₀ hq₁ hT i 3
      exact h.trans_eq (by unfold D; norm_num [Nat.factorial]; ring)
    exact (Finset.sum_le_sum fun i _ ↦ h i).trans_eq (by simp [M, nsmul_eq_mul])
  have hM₁ : (∫ x : X, ∑ i, min |x i| T ∂μ) ≤ M * D := by
    rw [integral_finsetSum _ (fun i _ ↦ hI₁ i)]
    have h (i : Fin (n + 1)) : (∫ x : X, min |x i| T ∂μ) ≤ D := by
      simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] using
        integral_openPathFlat_clippedAbs_pow_le hq₀ hq₁ hT i 1
    exact (Finset.sum_le_sum fun i _ ↦ h i).trans_eq (by simp [M, nsmul_eq_mul])
  have hMean : b ≤ (M / s) * D * (6 * A + L) := by
    unfold b V openPathClippedCubicEnvelope
    have h₃ : Integrable (fun x : X ↦ ∑ i, (min |x i| T) ^ 3) μ := integrable_finsetSum _ fun i _ ↦ hI 3 i
    have h₁ : Integrable (fun x : X ↦ ∑ i, min |x i| T) μ := integrable_finsetSum _ fun i _ ↦ hI₁ i
    rw [integral_add (h₃.const_mul _) (h₁.const_mul _), integral_const_mul, integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hM₃ (div_nonneg hA hs.le))
      (mul_le_mul_of_nonneg_left hM₁ (div_nonneg hL hs.le))).trans_eq (by ring)
  change (∫ x, Real.exp (V x) ∂μ) ≤ Real.exp ((M / s) * D * (6 * A + L) + M * (a * K) ^ 2)
  calc
    _ = Real.exp b * (∫ x, Real.exp (V x - b) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      change Real.exp (V x) = Real.exp b * Real.exp (V x - b)
      rw [← Real.exp_add, add_comm b, sub_add_cancel]
    _ ≤ Real.exp b * Real.exp (M * (a * K) ^ 2) := mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (add_le_add hMean le_rfl)

end NHBandPoisson
