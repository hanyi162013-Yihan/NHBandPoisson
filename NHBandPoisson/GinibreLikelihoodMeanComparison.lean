module

public import NHBandPoisson.GinibreQuarticStepError
public import NHBandPoisson.SquareMomentComparison

/-! Quadratic mean bounds control the change in the mean likelihood
from multiplication and from a logarithmic shift. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

private theorem abs_exp_sub_one_le_abs_mul_add (x : ℝ) :
    |Real.exp x-1|≤|x| *(Real.exp x+1) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)),abs_of_nonneg hx]
    exact (ginibre_exp_sub_one_le_mul_exp x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hx)
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx.le)),abs_of_neg hx]
    have h := Real.add_one_le_exp x
    have h₀ : 0≤(-x)*Real.exp x := mul_nonneg (neg_nonneg.mpr hx.le) (Real.exp_nonneg x)
    nlinarith only [h,h₀]

theorem abs_integral_exp_shift_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y B R : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hB : MemLp B 2 μ) (hR : MemLp R 2 μ)
    (hB₀ : ∀ x, 0≤B x) (hEq : ∀ x, Y x=B x*Real.exp (R x)) :
    |(∫ x, Y x ∂μ)-(∫ x, B x ∂μ)| ≤
      Real.sqrt (∫ x, (R x)^2 ∂μ) * Real.sqrt (∫ x, (Y x+B x)^2 ∂μ) := by
  have hYI := hY.integrable (by norm_num : (1 : ℝ≥0∞)≤2)
  have hBI := hB.integrable (by norm_num : (1 : ℝ≥0∞)≤2)
  have hY₀ (x : Ω) : 0≤Y x := by rw [hEq x]; exact mul_nonneg (hB₀ x) (Real.exp_nonneg _)
  let D (x : Ω) := |R x| *(Y x+B x)
  have hDI : Integrable D μ := hR.abs.integrable_mul (hY.add hB)
  have hPt (x : Ω) : |Y x-B x|≤D x := by
    have he : (Y x-B x)=B x*(Real.exp (R x)-1) := by rw [hEq x]; ring
    rw [he,abs_mul,abs_of_nonneg (hB₀ x)]
    refine (mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_abs_mul_add (R x)) (hB₀ x)).trans_eq ?_
    unfold D
    rw [hEq x]
    ring
  rw [← integral_sub hYI hBI]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((hYI.sub hBI).abs) hDI hPt).trans ?_)
  have h := integral_mul_norm_le_sqrt_integral_sq hR (hY.add hB)
  have hA (x : Ω) : |Y x+B x| = Y x+B x := abs_of_nonneg (add_nonneg (hY₀ x) (hB₀ x))
  simp only [Real.norm_eq_abs,Pi.add_apply,hA] at h
  exact h

theorem abs_integral_mul_sub_one_le_of_sq_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F G : Ω → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hF' : MemLp (fun x ↦ F x-1) 2 μ) (hG' : MemLp (fun x ↦ G x-1) 2 μ) :
    Integrable (fun x ↦ F x*G x) μ ∧
      |(∫ x, F x*G x ∂μ)-1| ≤ |(∫ x, F x ∂μ)-1|+|(∫ x, G x ∂μ)-1| +
        Real.sqrt (∫ x, (F x-1)^2 ∂μ)*Real.sqrt (∫ x, (G x-1)^2 ∂μ) := by
  let f (x : Ω) := F x-1
  let g (x : Ω) := G x-1
  let d (x : Ω) := f x*g x
  have hf : Integrable f μ := hF.sub (integrable_const 1)
  have hg : Integrable g μ := hG.sub (integrable_const 1)
  have hd : Integrable d μ := hF'.integrable_mul hG'
  have hSum (x : Ω) : F x*G x = 1+f x+g x+d x := by unfold f g d; ring
  have hI : Integrable (fun x ↦ F x*G x) μ := by
    simp_rw [hSum]
    exact (((integrable_const 1).add hf).add hg).add hd
  refine ⟨hI,?_⟩
  have hInt : (∫ x, F x*G x ∂μ)-1 =
      ((∫ x, F x ∂μ)-1)+((∫ x, G x ∂μ)-1)+(∫ x, d x ∂μ) := by
    simp_rw [hSum]
    have hh : Integrable (fun x ↦ 1+f x) μ := (integrable_const 1).add hf
    have hi : Integrable (fun x ↦ 1+f x+g x) μ := hh.add hg
    rw [integral_add hi hd,integral_add hh hg,integral_add (integrable_const 1) hf]
    unfold f g
    rw [integral_sub hF (integrable_const 1),integral_sub hG (integrable_const 1),integral_const]
    simp only [probReal_univ,one_smul]
    ring
  have hD : |(∫ x, d x ∂μ)| ≤ Real.sqrt (∫ x, (f x)^2 ∂μ)*Real.sqrt (∫ x, (g x)^2 ∂μ) := by
    refine abs_integral_le_integral_abs.trans ?_
    simp_rw [d,abs_mul,← Real.norm_eq_abs]
    exact integral_mul_norm_le_sqrt_integral_sq hF' hG'
  rw [hInt]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hD)

end NHBandPoisson
