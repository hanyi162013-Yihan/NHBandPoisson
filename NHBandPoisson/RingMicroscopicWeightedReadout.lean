module

public import NHBandPoisson.CriticalRingMicroscopicEmpiricalGaussian

/-! Weighted microscopic tests include spatial test functions
evaluated at the finite ring sites. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

def ringScaledLogEdgeWeightedAverage {L : ℕ} (W : ℝ)
    (w : Fin L → ℝ) (g : ℝ → ℝ) (x : Fin L → ℝ) : ℝ :=
  ((L:ℝ)⁻¹)*(∑ j : Fin L, w j*g (ringScaledLogMassEdge W j x))

theorem ringScaledLogEdgeWeightedAverage_one {L : ℕ} (W : ℝ) (g : ℝ → ℝ)
    (x : Fin L → ℝ) :
    ringScaledLogEdgeWeightedAverage W (fun _ ↦ 1) g x = ringScaledLogEdgeAverage W g x := by
  simp only [ringScaledLogEdgeWeightedAverage,ringScaledLogEdgeAverage,one_mul]

theorem measurable_ringScaledLogEdgeWeightedAverage {L : ℕ} (W : ℝ)
    (w : Fin L → ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (ringScaledLogEdgeWeightedAverage W w g) :=
  (Finset.measurable_sum _ fun j _ ↦ (hg.comp (measurable_ringScaledLogMassEdge W j)).const_mul _).const_mul _

theorem ringScaledLogEdgeWeightedAverage_sub {L : ℕ} (W : ℝ)
    (w : Fin L → ℝ) (g f : ℝ → ℝ) (x : Fin L → ℝ) :
    ringScaledLogEdgeWeightedAverage W w g x-ringScaledLogEdgeWeightedAverage W w f x =
      ringScaledLogEdgeWeightedAverage W w (fun z ↦ g z-f z) x := by
  unfold ringScaledLogEdgeWeightedAverage
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

theorem ringScaledLogEdgeWeightedAverage_const {L : ℕ} (W : ℝ)
    (w : Fin L → ℝ) (a : ℝ) (x : Fin L → ℝ) :
    ringScaledLogEdgeWeightedAverage W w (fun _ ↦ a) x = a*(((L:ℝ)⁻¹)*(∑ j, w j)) := by
  unfold ringScaledLogEdgeWeightedAverage
  rw [← Finset.sum_mul]
  ring

theorem abs_finWeightedAverage_le {L : ℕ} (hL : 0 < L) (w f : Fin L → ℝ)
    {D B : ℝ} (hD : 0 ≤ D) (hw : ∀ i, |w i| ≤ D) (hf : ∀ i, |f i| ≤ B) :
    |((L:ℝ)⁻¹)*(∑ j, w j*f j)| ≤ D*B := by
  have hL₀ : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hi : 0 ≤ ((L:ℝ)⁻¹) := inv_nonneg.mpr hL₀.le
  rw [abs_mul,abs_of_nonneg hi]
  calc
    _ ≤ ((L:ℝ)⁻¹)*(∑ j : Fin L, |w j*f j|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hi
    _ ≤ ((L:ℝ)⁻¹)*(∑ _ : Fin L, D*B) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hi
      rw [abs_mul]
      exact mul_le_mul (hw j) (hf j) (abs_nonneg _) hD
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
        inv_mul_cancel₀ hL₀.ne',one_mul]

theorem abs_ringScaledLogEdgeWeightedAverage_le {L : ℕ} (hL : 0 < L) (W : ℝ)
    (w : Fin L → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ i, |w i| ≤ D)
    {g : ℝ → ℝ} {B : ℝ} (hg : ∀ z, |g z| ≤ B) (x : Fin L → ℝ) :
    |ringScaledLogEdgeWeightedAverage W w g x| ≤ D*B :=
  abs_finWeightedAverage_le hL w (fun j ↦ g (ringScaledLogMassEdge W j x)) hD hw (fun _ ↦ hg _)

end NHBandPoisson
