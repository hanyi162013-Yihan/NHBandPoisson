module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Section 6.2. Integrate a power tail only above the natural scale of
the observable. A unit probability bound suffices below this scale. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

theorem revisedCore_mean_of_power_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ) (hF : Measurable F)
    (h0 : ∀ x, 0≤F x) {a C p : ℝ} (ha : 0<a) (hC : 0≤C) (hp : 1<p)
    (h : ∀ t : ℝ, a ≤ t → μ {x | t < F x} ≤ ENNReal.ofReal (C * (a/t)^p)) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal ((1+C/(p-1))*a) := by
  let T (t : ℝ) := μ {x | t < F x}
  have hsmall : (∫⁻ t in Ioc (0:ℝ) a, T t) ≤ ENNReal.ofReal a := by
    calc
      _ ≤ ∫⁻ _t in Ioc (0:ℝ) a, (1:ℝ≥0∞) := lintegral_mono fun _ ↦ prob_le_one
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,one_mul]
  have hn : -p < -1 := neg_lt_neg hp
  have hi : IntegrableOn (fun t : ℝ ↦ C*a^p*t^(-p)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt hn ha).const_mul _
  have hpos : ∀ᵐ t ∂volume.restrict (Ioi a), 0≤C*a^p*t^(-p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := ha.trans ht
    positivity
  have hlarge : (∫⁻ t in Ioi a, T t) ≤ ENNReal.ofReal (C/(p-1)*a) := by
    calc
      _ ≤ ∫⁻ t in Ioi a, ENNReal.ofReal (C*a^p*t^(-p)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0<t := ha.trans ht
        refine (h t (le_of_lt ht)).trans_eq ?_
        rw [Real.div_rpow ha.le ht'.le,Real.rpow_neg ht'.le,div_eq_mul_inv,mul_assoc]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi hpos,
          integral_const_mul,integral_Ioi_rpow_of_lt hn ha]
        have he : a^p*a^(-p+1) = a := by rw [← Real.rpow_add ha]; ring_nf; rw [Real.rpow_one]
        rw [show -(a^(-p+1))/(-p+1) = a^(-p+1)/(p-1) by
          rw [show -p+1 = -(p-1) by ring,neg_div_neg_eq]]
        congr 1
        rw [← mul_div_assoc,mul_assoc,he]
        ring
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ h0) hF.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi ha.le]
  refine (lintegral_union_le _ _ _).trans ((add_le_add hsmall hlarge).trans_eq ?_)
  rw [← ENNReal.ofReal_add ha.le (by positivity)]
  congr 1
  ring

theorem revisedCore_mean_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ) (hF : Measurable F)
    (h0 : ∀ x, 0≤F x) {a C : ℝ} (ha : 0<a) (hC : 0≤C)
    (h : ∀ t : ℝ, a ≤ t → μ {x | t < F x} ≤ ENNReal.ofReal (C * (a/t)^(11/10:ℝ))) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal ((1+10*C)*a) := by
  refine (revisedCore_mean_of_power_tail μ F hF h0 ha hC (by norm_num : (1:ℝ)<11/10) h).trans_eq ?_
  congr 1
  ring

end NHBandPoisson
