module

public import NHBandPoisson.GaussianLipschitzExponentialMoment
public import Mathlib.Data.Fin.Basic

/-! The square of a finite average integrates as the sum of its
two-point moments, with no independence assumption. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 3500000 in
theorem integral_finAverage_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {L : ℕ}
    (F : Fin L → Ω → ℝ) (hF : ∀ i, Measurable (F i)) {B : ℝ} (hB : 0 ≤ B)
    (hFB : ∀ i x, |F i x| ≤ B) :
    (∫ x, (((L:ℝ)⁻¹)*(∑ i, F i x))^2 ∂μ) =
      ((L:ℝ)⁻¹)^2*(∑ i : Fin L, ∑ j : Fin L, ∫ x, F i x*F j x ∂μ) := by
  let C (i j : Fin L) (x : Ω) := F i x*F j x
  have hI (i j : Fin L) : Integrable (C i j) μ := by
    apply integrable_of_measurable_abs_le ((hF i).mul (hF j))
    intro x
    change |F i x*F j x| ≤ B*B
    rw [abs_mul]
    exact mul_le_mul (hFB i x) (hFB j x) (abs_nonneg _) hB
  have hSq (x : Ω) : (((L:ℝ)⁻¹)*(∑ i, F i x))^2 =
      ((L:ℝ)⁻¹)^2*(∑ i : Fin L, ∑ j : Fin L, C i j x) := by
    rw [mul_pow,pow_two (∑ i, F i x),Finset.sum_mul]
    simp only [Finset.mul_sum,C]
  simp_rw [hSq]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ ↦ hI i j)

set_option maxHeartbeats 6300000 in
theorem integral_weightedCyclicAverage_sq_le_abs_pairAverage
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {L : ℕ} [NeZero L]
    (F : Fin L → Ω → ℝ) (hF : ∀ i, Measurable (F i)) {B : ℝ} (hB : 0 ≤ B)
    (hFB : ∀ i x, |F i x| ≤ B)
    (hCov : ∀ i j : Fin L, (∫ x, F i x*F (i+j) x ∂μ) = ∫ x, F 0 x*F j x ∂μ)
    (w : Fin L → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ i, |w i| ≤ D) :
    (∫ x, (((L:ℝ)⁻¹)*(∑ i, w i*F i x))^2 ∂μ) ≤
      D^2*((L:ℝ)⁻¹)*(∑ j : Fin L, |∫ x, F 0 x*F j x ∂μ|) := by
  let G (i : Fin L) (x : Ω) := w i*F i x
  let I (i j : Fin L) := ∫ x, F i x*F j x ∂μ
  have hG (i : Fin L) : Measurable (G i) := (hF i).const_mul _
  have hGB (i : Fin L) (x : Ω) : |G i x| ≤ D*B := by
    unfold G
    rw [abs_mul]
    exact mul_le_mul (hw i) (hFB i x) (abs_nonneg _) hD
  have hPair (i j : Fin L) : (∫ x, G i x*G j x ∂μ) ≤ D^2*|I i j| := by
    have hEq (x : Ω) : G i x*G j x = (w i*w j)*(F i x*F j x) := by dsimp [G]; ring
    simp_rw [hEq]
    rw [integral_const_mul]
    change (w i*w j)*I i j ≤ D^2*|I i j|
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hw i) (hw j) (abs_nonneg _) hD) (abs_nonneg _)
  have hShift (i : Fin L) : (∑ j, D^2*|I i j|) = D^2*(∑ j, |I 0 j|) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j ↦ D^2*|I i j|)]
    change (∑ j, D^2*|I i (i+j)|) = D^2*(∑ j, |I 0 j|)
    have hEq (j : Fin L) : I i (i+j) = I 0 j := hCov i j
    simp_rw [hEq,← Finset.mul_sum]
  have hL : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  change (∫ x, (((L:ℝ)⁻¹)*(∑ i, G i x))^2 ∂μ) ≤ D^2*((L:ℝ)⁻¹)*(∑ j, |I 0 j|)
  rw [integral_finAverage_sq μ G hG (mul_nonneg hD hB) hGB]
  calc
    _ ≤ ((L:ℝ)⁻¹)^2*(∑ i : Fin L, ∑ j : Fin L, D^2*|I i j|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hPair i j)
        (sq_nonneg _)
    _ = _ := by
      simp_rw [hShift,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [hL]

end NHBandPoisson
