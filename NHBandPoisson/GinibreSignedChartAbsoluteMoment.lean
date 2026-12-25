module

public import NHBandPoisson.GinibreSignedChartProduct

/-! Signed angular transport also bounds the original absolute
moment by the absolute moment on its decoded reference. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 4000000 in
theorem lintegral_enorm_ginibreSignedChart_product_le
    {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure S) (ν : Measure X) (ω : Measure Y)
    (T : Y→X) (A : X→ℂ) (hA : Measurable A) (M : Y→ℂ) (hM : Measurable M)
    (f : S×X→ℂ) (hf : Measurable f) (c : ℂ)
    (hT : Measurable T)
    (H : ∀ g : S×X→ℂ, Measurable g →
      Integrable (fun y : S×Y ↦ M y.2*g (y.1,T y.2)) (μ.prod ω) →
      Integrable (fun x : S×X ↦ A x.2*g x) (μ.prod ν) ∧
      (∫ x : S×X,A x.2*g x ∂μ.prod ν)=
        c*(∫ y : S×Y,M y.2*g (y.1,T y.2) ∂μ.prod ω))
    (hI : Integrable (fun y : S×Y ↦ M y.2*f (y.1,T y.2)) (μ.prod ω)) :
    (∫⁻ x : S×X,‖A x.2*f x‖ₑ ∂μ.prod ν)≤
      ‖c‖ₑ*(∫⁻ y : S×Y,‖M y.2*f (y.1,T y.2)‖ₑ ∂μ.prod ω) := by
  let p (x : X) := (‖A x‖:ℂ)/A x
  let g (x : S×X) := p x.2*(‖f x‖:ℂ)
  have hpM : Measurable p := (Complex.measurable_ofReal.comp hA.norm).div hA
  have hg : Measurable g := (hpM.comp measurable_snd).mul (Complex.measurable_ofReal.comp hf.norm)
  have hp (x : X) : ‖p x‖≤1 := by
    unfold p
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hx : A x=0
    · simp [hx]
    · rw [div_self (norm_ne_zero_iff.mpr hx)]
  have hpA (x : X) : A x*p x=(‖A x‖:ℂ) := by
    by_cases hx : A x=0
    · simp [hx]
    · unfold p
      rw [mul_comm (A x),div_mul_cancel₀ _ hx]
  have hLeft (x : S×X) : A x.2*g x=(‖A x.2*f x‖:ℂ) := by
    unfold g
    rw [← mul_assoc,hpA,norm_mul,Complex.ofReal_mul]
  have hRight (y : S×Y) : ‖M y.2*g (y.1,T y.2)‖≤‖M y.2*f (y.1,T y.2)‖ := by
    unfold g
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hp _)) (norm_nonneg _)
  let G (y : S×Y) := M y.2*g (y.1,T y.2)
  have hG : Measurable G := (hM.comp measurable_snd).mul
    (hg.comp (measurable_fst.prodMk (hT.comp measurable_snd)))
  have hgI : Integrable G (μ.prod ω) := hI.norm.mono' hG.aestronglyMeasurable (ae_of_all _ hRight)
  obtain ⟨_,hEq⟩ := H g hg hgI
  obtain ⟨hAf,_⟩ := H f hf hI
  let b (x : S×X) := ‖A x.2*f x‖
  have hIeq : (∫ x : S×X,A x.2*g x ∂μ.prod ν)=((∫ x : S×X,b x ∂μ.prod ν:ℝ):ℂ) := by
    calc
      _ = ∫ x : S×X,(b x:ℂ) ∂μ.prod ν := integral_congr_ae (ae_of_all _ hLeft)
      _ = _ := integral_complex_ofReal (μ:=μ.prod ν) (f:=b)
  have hNorm : (∫⁻ x : S×X,‖A x.2*f x‖ₑ ∂μ.prod ν)=
      ‖∫ x : S×X,A x.2*g x ∂μ.prod ν‖ₑ := by
    rw [hIeq,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    rw [ofReal_integral_eq_lintegral_ofReal hAf.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    simp only [b,ofReal_norm]
  rw [hNorm,hEq,enorm_mul]
  refine mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm G).trans (lintegral_mono fun y ↦ ?_))
  simp only [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hRight y)

end NHBandPoisson
