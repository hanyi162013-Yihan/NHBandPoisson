module

public import NHBandPoisson.AmplitudeSiteForm

/-! The centered variance and mean under a relative change in the shares. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

theorem amplitudeVariance_eq_sum_centered (p : I → ℝ) (d : I → ℂ) (hp : ∑ j, p j = 1) :
    amplitudeVariance p d = ∑ j, p j * ‖d j - amplitudeMean p d‖ ^ 2 := by
  rw [← amplitudeVariance_sub_const p d (amplitudeMean p d) hp]
  unfold amplitudeVariance
  rw [amplitudeMean_sub_const p d _ hp, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]

theorem amplitudeVariance_nonneg (p : I → ℝ) (d : I → ℂ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : 0 ≤ amplitudeVariance p d := by
  rw [amplitudeVariance_eq_sum_centered p d hs]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)

theorem amplitudeVariance_le_of_share_le {p q : I → ℝ} (d : I → ℂ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) {R : ℝ} (hR : ∀ i, p i ≤ R * q i) :
    amplitudeVariance p d ≤ R * amplitudeVariance q d := by
  rw [← amplitudeVariance_sub_const p d (amplitudeMean q d) hp, amplitudeVariance_eq_sum_centered q d hq]
  unfold amplitudeVariance
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    (mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _)).trans_eq (by ring)

private theorem sum_weighted_norm_le_sqrt (q : I → ℝ) (d : I → ℂ)
    (hQ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1) :
    (∑ i, q i * ‖d i‖) ≤ Real.sqrt (∑ i, q i * ‖d i‖ ^ 2) := by
  have h := norm_amplitudeMean_sq_le q (fun i ↦ (‖d i‖ : ℂ)) hQ Finset.univ
  have h₀ : 0 ≤ ∑ i, q i * ‖d i‖ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQ i) (norm_nonneg _)
  have h₁ : 0 ≤ ∑ i, q i * ‖d i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQ i) (sq_nonneg _)
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg h₀, abs_of_nonneg (norm_nonneg (_ : ℂ)), hq, one_mul] at h
  exact le_of_sq_le_sq (h.trans_eq (Real.sq_sqrt h₁).symm) (Real.sqrt_nonneg _)

theorem norm_amplitudeMean_sub_le_of_share_le {p q : I → ℝ} (d : I → ℂ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (hQ : ∀ i, 0 ≤ q i)
    {R : ℝ} (hR : 1 ≤ R) (hpq : ∀ i, p i ≤ R * q i) (hqp : ∀ i, q i ≤ R * p i) :
    ‖amplitudeMean p d - amplitudeMean q d‖ ≤ (R - 1) * Real.sqrt (amplitudeVariance q d) := by
  let f (i : I) := d i - amplitudeMean q d
  have he (i : I) : |p i - q i| ≤ (R - 1) * q i := by
    have h₀ : 0 ≤ R - 1 := sub_nonneg.mpr hR
    by_cases h : p i ≤ q i
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have h' := mul_le_mul_of_nonneg_left h h₀
      linarith only [h', hqp i]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      linarith only [hpq i]
  have hEq : amplitudeMean p d - amplitudeMean q d = ∑ i, ((p i - q i : ℝ) : ℂ) * f i := by
    have hP := (amplitudeMean_sub_const p d (amplitudeMean q d) hp).symm
    have hQ' := amplitudeMean_sub_const q d (amplitudeMean q d) hq
    change amplitudeMean q f = _ at hQ'
    rw [sub_self] at hQ'
    change _ = amplitudeMean p f at hP
    rw [hP, ← sub_zero (amplitudeMean p f), ← hQ']
    simp only [amplitudeMean, ← Finset.sum_sub_distrib, Complex.ofReal_sub, sub_mul]
  rw [hEq, amplitudeVariance_eq_sum_centered q d hq]
  calc
    _ ≤ ∑ i, ‖((p i - q i : ℝ) : ℂ) * f i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (R - 1) * (q i * ‖f i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_weighted_norm_le_sqrt q f hQ hq) (sub_nonneg.mpr hR)

end NHBandPoisson
