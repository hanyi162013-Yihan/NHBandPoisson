module

public import NHBandPoisson.RingMicroscopicWeightedReadout
public import NHBandPoisson.PolynomialGrowthClipping

/-! Uniform moments of individual edges bound the mean-square effect
of clipping a test before averaging across the full ring. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 6300000 in
theorem integrable_and_integral_ringScaledLogEdgeWeightedAverage_sub_clip_sq_le
    {L : ℕ} (hL : 0 < L) (W : ℝ) (P : Measure (Fin L → ℝ))
    (w : Fin L → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ j, |w j| ≤ D)
    {g : ℝ → ℝ} (hg : Continuous g) {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R)
    (p : ℕ) (hBound : ∀ x, |g x| ≤ B*(1+|x|^p)) {C : ℝ}
    (hMom : ∀ j : Fin L,
      Integrable (fun x ↦ |ringScaledLogMassEdge W j x|^((p+1)*2)) P ∧
      (∫ x, |ringScaledLogMassEdge W j x|^((p+1)*2) ∂P) ≤ C) :
    let g' := g ∘ symmetricRealClip R
    let E (x : Fin L → ℝ) := (ringScaledLogEdgeWeightedAverage W w g x-ringScaledLogEdgeWeightedAverage W w g' x)^2
    Integrable E P ∧ (∫ x, E x ∂P) ≤ (D*(4*B/R))^2*C := by
  intro g' E
  let c := D*(4*B/R)
  let Z (j : Fin L) := ringScaledLogMassEdge W j
  let F (j : Fin L) (x : Fin L → ℝ) := w j*(g (Z j x)-g' (Z j x))
  let V (j : Fin L) (x : Fin L → ℝ) := |Z j x|^((p+1)*2)
  let U (x : Fin L → ℝ) := ((L:ℝ)⁻¹)*(∑ j, V j x)
  have hL₀ : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hLe (j : Fin L) (x : Fin L → ℝ) : (F j x)^2 ≤ c^2*(V j x) := by
    have h₁ := abs_sub_comp_symmetricRealClip_le hB p hR hBound (Z j x)
    have h : |F j x| ≤ c*|Z j x|^(p+1) := by
      have h₂ := mul_le_mul (hw j) h₁ (abs_nonneg _) hD
      change |w j*(g (Z j x)-g (symmetricRealClip R (Z j x)))| ≤ _
      rw [abs_mul]
      exact h₂.trans_eq (by dsimp [c]; ring)
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow c,← pow_mul] at h'
    exact h'
  have hE (x : Fin L → ℝ) : E x = (((L:ℝ)⁻¹)*(∑ j, F j x))^2 := by
    unfold E
    rw [ringScaledLogEdgeWeightedAverage_sub]
    rfl
  have hPoint (x : Fin L → ℝ) : E x ≤ c^2*U x := by
    rw [hE,mul_pow]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L))) (f := fun j ↦ F j x)
    rw [Finset.card_univ,Fintype.card_fin] at h
    calc
      _ ≤ ((L:ℝ)⁻¹)^2*((L:ℝ)*(∑ j, (F j x)^2)) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = ((L:ℝ)⁻¹)*(∑ j, (F j x)^2) := by field_simp [hL₀.ne']
      _ ≤ ((L:ℝ)⁻¹)*(∑ j, c^2*V j x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hLe j x) (inv_nonneg.mpr hL₀.le)
      _ = _ := by rw [← Finset.mul_sum]; dsimp [U]; ring
  have hU : Integrable U P :=
    (integrable_finsetSum _ (fun j _ ↦ (hMom j).1)).const_mul _
  have hEm : Measurable E := ((measurable_ringScaledLogEdgeWeightedAverage W w hg.measurable).sub
    (measurable_ringScaledLogEdgeWeightedAverage W w (hg.comp (continuous_symmetricRealClip R)).measurable)).pow_const _
  have hEI : Integrable E P := by
    apply (hU.const_mul (c^2)).mono' hEm.aestronglyMeasurable
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPoint x
  have hMean : (∫ x, U x ∂P) ≤ C := by
    unfold U
    rw [integral_const_mul,integral_finsetSum _ (fun j _ ↦ (hMom j).1)]
    calc
      _ ≤ ((L:ℝ)⁻¹)*(∑ _ : Fin L, C) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hMom j).2) (inv_nonneg.mpr hL₀.le)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
          inv_mul_cancel₀ hL₀.ne',one_mul]
  refine ⟨hEI,(integral_mono hEI (hU.const_mul _) hPoint).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hMean (sq_nonneg _)


theorem integrable_and_integral_ringScaledLogEdgeAverage_sub_clip_sq_le
    {L : ℕ} (hL : 0 < L) (W : ℝ) (P : Measure (Fin L → ℝ))
    {g : ℝ → ℝ} (hg : Continuous g) {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R)
    (p : ℕ) (hBound : ∀ x, |g x| ≤ B*(1+|x|^p)) {C : ℝ}
    (hMom : ∀ j : Fin L,
      Integrable (fun x ↦ |ringScaledLogMassEdge W j x|^((p+1)*2)) P ∧
      (∫ x, |ringScaledLogMassEdge W j x|^((p+1)*2) ∂P) ≤ C) :
    let g' := g ∘ symmetricRealClip R
    let E (x : Fin L → ℝ) := (ringScaledLogEdgeAverage W g x-ringScaledLogEdgeAverage W g' x)^2
    Integrable E P ∧ (∫ x, E x ∂P) ≤ (4*B/R)^2*C := by
  have h := integrable_and_integral_ringScaledLogEdgeWeightedAverage_sub_clip_sq_le hL W P
    (fun _ ↦ 1) zero_le_one (fun _ ↦ by norm_num) hg hB hR p hBound hMom
  simpa only [ringScaledLogEdgeWeightedAverage_one,one_mul] using h

end NHBandPoisson
