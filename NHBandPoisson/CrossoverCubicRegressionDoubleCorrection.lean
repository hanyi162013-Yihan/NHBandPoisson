module

public import NHBandPoisson.CrossoverCubicRegressionLinearWeight
public import Mathlib.Algebra.Order.Chebyshev

/-! Two regressions in the same cubic monomial cost a mesh average
of the third factor, multiplied by the squared Gaussian endpoint. -/

@[expose] public noncomputable section

namespace NHBandPoisson

open Finset

theorem abs_sum_crossoverCubicRegressionDoubleCorrection_le
    {L : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {I : Type*} [Fintype I] (u : Fin L → ℝ) (z : I → ℝ)
    (a b : Fin L → I → ℝ)
    (ha : ∀ i j, |a i j| ≤ B / Real.sqrt (L : ℝ))
    (hb : ∀ i j, |b i j| ≤ B / Real.sqrt (L : ℝ)) :
    |∑ i, u i * (∑ j, a i j * z j) * (∑ j, b i j * z j)| ≤
      B ^ 2 * Fintype.card I * (∑ j, (z j) ^ 2) * ((∑ i, |u i|) / L) := by
  let d := B / Real.sqrt (L : ℝ)
  let e := ∑ j, |z j|
  have hd : 0 ≤ d := div_nonneg hB (Real.sqrt_nonneg _)
  have he : 0 ≤ e := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hBlock (c : I → ℝ) (hc : ∀ j, |c j| ≤ d) : |∑ j, c j * z j| ≤ d * e := by
    calc
      _ ≤ ∑ j, |c j * z j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, d * |z j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hc j) (abs_nonneg _)
      _ = _ := Finset.mul_sum _ _ _ |>.symm
  have hCauchy : e ^ 2 ≤ Fintype.card I * ∑ j, (z j) ^ 2 := by
    simpa only [e, Finset.card_univ, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I)) (f := fun j ↦ |z j|))
  have hSite (i : Fin L) :
      |u i * (∑ j, a i j * z j) * (∑ j, b i j * z j)| ≤ |u i| * (d * e) ^ 2 := by
    rw [abs_mul, abs_mul, mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hBlock _ (ha i)) (hBlock _ (hb i)) (abs_nonneg _) (mul_nonneg hd he))
      (abs_nonneg _)
  calc
    _ ≤ ∑ i, |u i * (∑ j, a i j * z j) * (∑ j, b i j * z j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |u i| * (d * e) ^ 2 := Finset.sum_le_sum fun i _ ↦ hSite i
    _ = (∑ i, |u i|) * (d ^ 2 * e ^ 2) := by rw [← Finset.sum_mul, mul_pow]
    _ ≤ (∑ i, |u i|) * (d ^ 2 * (Fintype.card I * ∑ j, (z j) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCauchy (sq_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    _ = _ := by
      dsimp [d]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
      ring

theorem sum_sq_crossoverCubicRegressionWeightedCoefficient_le
    {L : ℕ} {B : ℝ} (v u : Fin L → ℝ)
    (hv : ∀ i, |v i| ≤ B / Real.sqrt (L : ℝ)) :
    (∑ i, (v i * u i) ^ 2) ≤ B ^ 2 * ((∑ i, (u i) ^ 2) / (L : ℝ)) := by
  have hSquare (i : Fin L) : (v i) ^ 2 ≤ B ^ 2 / (L : ℝ) := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg L), ← div_pow, ← sq_abs (v i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  calc
    _ ≤ ∑ i, (B ^ 2 / (L : ℝ)) * (u i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hSquare i) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

end NHBandPoisson
