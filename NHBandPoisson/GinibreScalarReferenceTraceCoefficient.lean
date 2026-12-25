module

public import NHBandPoisson.GinibreScalarReferenceFactorMoments
public import NHBandPoisson.GinibreFlatRadialTrace

/-! Centered Wishart trace estimates with the uniform scalar phase coefficient. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3500000 in
theorem lintegral_ginibreWeightedScalarReference_scaled_radial_trace_moments
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ω : Measure Z) [SFinite ω] (hμ : μ Set.univ≤1) (hω : ω Set.univ≤1)
    (w : Z → ℝ≥0∞) (hw : Measurable w) {B : ℝ≥0∞} (hB : B≠⊤) (hw₂ : (∫⁻ z, (w z)^2 ∂ω)≤B)
    {k l W : ℕ} (hk : 0<k) (hW : 4≤W) (p : ℕ) {a c C : ℝ} (ha : 0≤a) (hc : |c|≤C)
    (ha' : a*C≤(W:ℝ)/2) (hh : (l+1:ℝ)/W≤1) :
    let Y := Fin (l+1) → Matrix (Fin k) (Fin k) ℂ
    let ν := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W k)
    let η := μ.prod (ν.prod (ω.withDensity w))
    let s := ENNReal.ofReal (Real.sqrt ((l+1:ℝ)/W))
    let u (x : X×Y×Z) := c*ginibreWishartFieldCenteredTrace x.2.1
    (∫⁻ x, ENNReal.ofReal (|u x|^p) ∂η)≤
        (ENNReal.ofReal (C^p)*B^(1/2:ℝ)*(2*ENNReal.ofReal ((p.factorial:ℝ)*Real.exp (2*(k:ℝ)))))*s^p ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (a*|u x|)) ∂η)≤
        B^(1/2:ℝ)*2*ENNReal.ofReal (Real.exp (2*(k:ℝ)*(a*C)^2)) := by
  intro Y ν η s u
  have hC : 0≤C := (abs_nonneg _).trans hc
  obtain ⟨hPow,hExp⟩ := lintegral_ginibreWeightedScalarReference_radial_trace_moments μ ω hμ hω w hw hB hw₂
    (l:=l) hk hW p (mul_nonneg ha hC) ha'
  let F (x : X×Y×Z) := |ginibreWishartFieldCenteredTrace x.2.1|
  have hPt (x : X×Y×Z) : |u x|≤C*F x := by
    unfold u F
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  constructor
  · calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (C^p)*ENNReal.ofReal ((F x)^p) ∂η := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (|u x|^p)≤ENNReal.ofReal (C^p)*ENNReal.ofReal ((F x)^p)
        rw [← ENNReal.ofReal_mul (pow_nonneg hC _),← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hPt x) _)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl hPow).trans_eq ?_
        unfold s
        rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
        ring
  · refine (lintegral_mono (g:=fun x ↦ ENNReal.ofReal (Real.exp ((a*C)*F x))) ?_).trans ?_
    · intro x
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hPt x) ha
    · refine hExp.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
      exact mul_le_of_le_one_right (by positivity) hh

end NHBandPoisson
