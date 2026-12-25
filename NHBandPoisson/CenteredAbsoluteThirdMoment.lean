module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! A second and fourth moment bound controls the absolute third
moment by an elementary quadratic inequality. -/

@[expose] public noncomputable section

open Filter MeasureTheory

namespace NHBandPoisson

theorem integrable_abs_cube_and_le_of_second_fourth_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) (h₂ : Integrable (fun ω ↦ (X ω)^2) μ)
    (h₄ : Integrable (fun ω ↦ (X ω)^4) μ)
    {V K : ℝ} (hV : 0 < V) (hM : (∫ ω, (X ω)^2 ∂μ) = V)
    (hBound : (∫ ω, (X ω)^4 ∂μ) ≤ K*V^2) :
    Integrable (fun ω ↦ |X ω|^3) μ ∧
      (∫ ω, |X ω|^3 ∂μ) ≤ ((K+1)/2)*V*Real.sqrt V := by
  let r := Real.sqrt V
  have hr : 0 < r := Real.sqrt_pos.mpr hV
  have hr₂ : r^2 = V := Real.sq_sqrt hV.le
  have hPoint (x : ℝ) (s : ℝ) : 2*s*|x|^3 ≤ x^4+s^2*x^2 := by
    have h := sq_nonneg (|x|^2-s*|x|)
    rw [show x^4 = (x^2)^2 by ring, ← sq_abs x]
    nlinarith
  have hI : Integrable (fun ω ↦ |X ω|^3) μ := by
    refine (h₄.add h₂).mono' ((continuous_abs.measurable.comp hX).pow_const 3).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |X ω|^3)]
    change |X ω|^3 ≤ (X ω)^4+(X ω)^2
    have h := hPoint (X ω) 1
    simp only [mul_one, one_pow, one_mul] at h
    have h₀ : 0 ≤ |X ω|^3 := by positivity
    linarith
  refine ⟨hI, ?_⟩
  have h := integral_mono (hI.const_mul (2*r)) (h₄.add (h₂.const_mul (r^2)))
    (fun ω ↦ hPoint (X ω) r)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add h₄ (h₂.const_mul (r^2)), integral_const_mul, hM, hr₂] at h
  have hr₀ : 0 < 2*r := mul_pos (by norm_num) hr
  apply (mul_le_mul_iff_right₀ hr₀).mp
  have he : (2*r)*(((K+1)/2)*V*r) = (K+1)*V^2 := by
    calc
      _ = (K+1)*V*r^2 := by ring
      _ = _ := by rw [hr₂, pow_two, mul_assoc]
  change (2*r)*(∫ ω, |X ω|^3 ∂μ) ≤ (2*r)*(((K+1)/2)*V*r)
  rw [he]
  nlinarith

end NHBandPoisson
