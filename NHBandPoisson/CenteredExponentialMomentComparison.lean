module

public import NHBandPoisson.GaussianLipschitzExponentialMoment
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Centered exponentials have mean at least one. Cauchy--Schwarz
combines bounds for two terms in the log density. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem one_le_integral_exp_centered {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hF : Integrable f μ) {t : ℝ}
    (hE : Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂μ))) μ) :
    1 ≤ ∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ := by
  let m := ∫ x, f x ∂μ
  let F (x : X) := t * (f x - m)
  have hI : Integrable F μ := (hF.sub (integrable_const _)).const_mul _
  have h := integral_mono (hI.add (integrable_const 1)) hE fun x ↦ Real.add_one_le_exp (F x)
  have hMean : (∫ x, F x ∂μ) = 0 := by
    unfold F
    rw [integral_const_mul, integral_sub hF (integrable_const _), integral_const]
    simp [measureReal_def, m]
  change (∫ x, F x + 1 ∂μ) ≤ _ at h
  rw [integral_add hI (integrable_const 1), hMean, integral_const] at h
  simpa [measureReal_def] using h

theorem integrable_integral_exp_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hF : Integrable (fun x ↦ Real.exp (2 * f x)) μ)
    (hG : Integrable (fun x ↦ Real.exp (2 * g x)) μ) :
    Integrable (fun x ↦ Real.exp (f x + g x)) μ ∧
      (∫ x, Real.exp (f x + g x) ∂μ) ≤
        Real.sqrt (∫ x, Real.exp (2 * f x) ∂μ) * Real.sqrt (∫ x, Real.exp (2 * g x) ∂μ) := by
  have hSq (r : ℝ) : Real.exp (2 * r) = Real.exp r ^ 2 := by rw [pow_two, ← Real.exp_add, two_mul]
  simp_rw [hSq] at hF hG ⊢
  have hF₂ := (memLp_two_iff_integrable_sq hf.exp.aestronglyMeasurable).mpr hF
  have hG₂ := (memLp_two_iff_integrable_sq hg.exp.aestronglyMeasurable).mpr hG
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ (fun _ ↦ (Real.exp_pos _).le : ∀ x, 0 ≤ Real.exp (f x)))
    (ae_of_all μ (fun _ ↦ (Real.exp_pos _).le : ∀ x, 0 ≤ Real.exp (g x)))
    (show MemLp (fun x ↦ Real.exp (f x)) (ENNReal.ofReal 2) μ from by simpa using hF₂)
    (show MemLp (fun x ↦ Real.exp (g x)) (ENNReal.ofReal 2) μ from by simpa using hG₂)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  simp_rw [Real.exp_add]
  exact ⟨hF₂.integrable_mul hG₂, h⟩

end NHBandPoisson
