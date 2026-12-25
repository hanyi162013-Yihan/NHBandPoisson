module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! A lower bound on the spectral coordinate of an amplitude form. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

/-- Mean of the complex increments under the neighborhood shares. -/
noncomputable def amplitudeMean (p : I → ℝ) (d : I → ℂ) : ℂ :=
  ∑ j, (p j : ℂ) * d j

/-- The centered amplitude variance under the neighborhood shares. -/
noncomputable def amplitudeVariance (p : I → ℝ) (d : I → ℂ) : ℝ :=
  (∑ j, p j * ‖d j‖ ^ 2) - ‖amplitudeMean p d‖ ^ 2

/-- The complete amplitude form, including the spread deterministic mean. -/
noncomputable def amplitudeForm (p : I → ℝ) (d : I → ℂ) (b : ℝ) (k : I) (z ξ : ℂ) : ℝ :=
  amplitudeVariance p d + b * p k * ‖z * amplitudeMean p d - ξ‖ ^ 2

omit [Fintype I] in
theorem norm_amplitudeMean_sq_le (p : I → ℝ) (d : I → ℂ) (hp : ∀ j, 0 ≤ p j)
    (s : Finset I) :
    ‖∑ j ∈ s, (p j : ℂ) * d j‖ ^ 2 ≤ (∑ j ∈ s, p j) * ∑ j ∈ s, p j * ‖d j‖ ^ 2 := by
  have hn : ‖∑ j ∈ s, (p j : ℂ) * d j‖ ≤ ∑ j ∈ s, p j * ‖d j‖ := by
    calc
      _ ≤ ∑ j ∈ s, ‖(p j : ℂ) * d j‖ := norm_sum_le _ _
      _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)]
  have hs : 0 ≤ ∑ j ∈ s, p j * ‖d j‖ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (norm_nonneg _)
  apply ((sq_le_sq₀ (norm_nonneg _) hs).2 hn).trans
  have H := Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ Real.sqrt (p j))
    (fun j ↦ Real.sqrt (p j) * ‖d j‖)
  simp_rw [← mul_assoc, ← pow_two (Real.sqrt (p _)), Real.sq_sqrt (hp _), mul_pow] at H
  simp_rw [Real.sq_sqrt (hp _)] at H
  exact H

theorem amplitudeVariance_lower (p : I → ℝ) (d : I → ℂ) (hp : ∀ j, 0 ≤ p j)
    (hsum : ∑ j, p j = 1) (k : I) (hd : d k = 0) :
    p k * ‖amplitudeMean p d‖ ^ 2 ≤ amplitudeVariance p d := by
  classical
  let s := (Finset.univ : Finset I).erase k
  have hp' : ∑ j ∈ s, p j = 1 - p k := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset I)) p (Finset.mem_univ k)
    change (∑ j ∈ s, p j) + p k = _ at h
    linarith only [hsum, h]
  have hd₁ : (∑ j ∈ s, (p j : ℂ) * d j) = amplitudeMean p d := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset I))
      (fun j ↦ (p j : ℂ) * d j) (Finset.mem_univ k)
    simpa only [s, amplitudeMean, hd, mul_zero, add_zero] using h
  have hd₂ : (∑ j ∈ s, p j * ‖d j‖ ^ 2) = ∑ j, p j * ‖d j‖ ^ 2 := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset I))
      (fun j ↦ p j * ‖d j‖ ^ 2) (Finset.mem_univ k)
    simpa only [s, hd, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using h
  have hc := norm_amplitudeMean_sq_le p d hp s
  rw [hp', hd₁, hd₂] at hc
  have hc' := norm_amplitudeMean_sq_le p d hp Finset.univ
  rw [hsum, one_mul] at hc'
  unfold amplitudeVariance
  have hprod := mul_le_mul_of_nonneg_left hc' (hp k)
  change p k * ‖amplitudeMean p d‖ ^ 2 ≤ p k * (∑ j, p j * ‖d j‖ ^ 2) at hprod
  linarith only [hc, hprod]

/-- Appendix B.4. The row form controls the spectral coordinate with a
uniform fraction of the own-block share. -/
theorem amplitudeForm_spectral_lower (p : I → ℝ) (d : I → ℂ) (hp : ∀ j, 0 ≤ p j)
    (hsum : ∑ j, p j = 1) (k : I) (hd : d k = 0) {b : ℝ} (hb : 3 ≤ b)
    (z ξ : ℂ) (hz : ‖z‖ ≤ 1) :
    (3 / 4 : ℝ) * p k * ‖ξ‖ ^ 2 ≤ amplitudeForm p d b k z ξ := by
  let m := amplitudeMean p d
  have hnorm : ‖ξ‖ ≤ ‖m‖ + ‖z * m - ξ‖ := by
    calc
      ‖ξ‖ = ‖z * m - (z * m - ξ)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖z * m‖ + ‖z * m - ξ‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hz) _
  have hnorm2 := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖m‖ + ‖z * m - ξ‖)).2 hnorm
  have he : (3 / 4 : ℝ) * ‖ξ‖ ^ 2 ≤ ‖m‖ ^ 2 + 3 * ‖z * m - ξ‖ ^ 2 := by
    nlinarith only [hnorm2, sq_nonneg (‖m‖ - 3 * ‖z * m - ξ‖)]
  have hphe := mul_le_mul_of_nonneg_left he (hp k)
  have hV := amplitudeVariance_lower p d hp hsum k hd
  have hb' : 3 * p k * ‖z * m - ξ‖ ^ 2 ≤ b * p k * ‖z * m - ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (hp k)) (sq_nonneg _)
  change (3 / 4 : ℝ) * p k * ‖ξ‖ ^ 2 ≤
    amplitudeVariance p d + b * p k * ‖z * m - ξ‖ ^ 2
  linarith only [hphe, hV, hb']

end NHBandPoisson
