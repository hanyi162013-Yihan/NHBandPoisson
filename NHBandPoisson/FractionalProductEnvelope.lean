module

public import NHBandPoisson.PinnedRatioMoments
public import NHBandPoisson.FractionalMomentMonotonicity

/-! A fractional-moment bound for a sum of changes multiplied by an
independent nonnegative factor. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem scalarSquarePower_add_le {p : ℝ} (hp : 0<p) (hp' : p≤1/2) (u v : ℂ) :
    scalarSquarePower p (u+v) ≤ scalarSquarePower p u + scalarSquarePower p v := by
  have h : 0<2*p := by positivity
  simp only [scalarSquarePower_eq_ofReal_norm_rpow]
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal
    ((Real.rpow_le_rpow (norm_nonneg _) (norm_add_le u v) h.le).trans
      (real_add_rpow_le_sum (norm_nonneg _) (norm_nonneg _) h (by linarith)))

theorem lintegral_scalarSquarePower_mul_two_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F G : Ω → ℂ) (hF : Measurable F) (hG : Measurable G) (q : ℝ) :
    (∫⁻ ω, scalarSquarePower (q/2) (F ω*G ω) ∂μ)≤
      (∫⁻ ω, scalarSquarePower q (F ω) ∂μ)^(1/2 : ℝ) *
        (∫⁻ ω, scalarSquarePower q (G ω) ∂μ)^(1/2 : ℝ) := by
  have h := ENNReal.lintegral_mul_norm_pow_le
    (((measurable_scalarSquarePower q).comp hF).aemeasurable (μ := μ))
    (((measurable_scalarSquarePower q).comp hG).aemeasurable (μ := μ))
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simpa only [Function.comp_apply,scalarSquarePower_root,scalarSquarePower_mul] using h

theorem lintegral_scalarSquarePower_le_largerPower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℂ) (hF : Measurable F)
    {p q : ℝ} (hp : 0<p) (hpq : p≤q) :
    (∫⁻ ω, scalarSquarePower p (F ω) ∂μ)≤
      (∫⁻ ω, scalarSquarePower q (F ω) ∂μ)^(p/q) := by
  have hq : 0<q := hp.trans_le hpq
  have hr : 0<p/q := div_pos hp hq
  have he (u : ℂ) : (scalarSquarePower q u)^(p/q)=scalarSquarePower p u := by
    rw [scalarSquarePower_rpow q u hr.le,show q*(p/q)=p by field_simp [hq.ne']]
  have h := lintegral_fractionalPower_le_of_probability μ
    (fun ω ↦ scalarSquarePower q (F ω)) ((measurable_scalarSquarePower q).comp hF)
      hr (div_le_one_of_le₀ hpq hq.le)
  simpa only [he] using h

theorem lintegral_scalarSquarePower_le_prod_sum {Ω V I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V] [Fintype I] (μ : Measure Ω) (ν : Measure V)
    [SFinite μ] [SFinite ν] (F : I → Ω → ℂ) (hF : ∀ i, Measurable (F i))
    (G : V → ℝ) (hG : Measurable G) (hG₀ : ∀ v, 0≤G v)
    (T : Ω × V → ℂ) {p : ℝ} (hp : 0<p) (hp' : p≤1/2)
    (h : ∀ᵐ x ∂μ.prod ν, ‖T x‖≤G x.2*∑ i, ‖F i x.1‖) :
    (∫⁻ x, scalarSquarePower p (T x) ∂μ.prod ν)≤
      (∑ i, ∫⁻ ω, scalarSquarePower p (F i ω) ∂μ) *
        ∫⁻ v, ENNReal.ofReal ((G v)^(2*p)) ∂ν := by
  let L (ω : Ω) := ∑ i, scalarSquarePower p (F i ω)
  let K (v : V) := ENNReal.ofReal ((G v)^(2*p))
  have hL : Measurable L := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_scalarSquarePower p).comp (hF i)
  have hK : Measurable K :=
    ENNReal.measurable_ofReal.comp ((measurable_realRpow_const (2*p)).comp hG)
  calc
    _ ≤ ∫⁻ x, L x.1 * K x.2 ∂μ.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      rw [scalarSquarePower_eq_ofReal_norm_rpow]
      unfold L K
      simp_rw [scalarSquarePower_eq_ofReal_norm_rpow]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      apply ENNReal.ofReal_le_ofReal
      have hS : 0≤∑ i, ‖F i x.1‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      calc
        _ ≤ (G x.2*(∑ i, ‖F i x.1‖))^(2*p) :=
          Real.rpow_le_rpow (norm_nonneg _) hx (by positivity)
        _ = ((∑ i, ‖F i x.1‖)^(2*p))*(G x.2)^(2*p) :=
          (Real.mul_rpow (hG₀ _) hS).trans (mul_comm ..)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (real_finset_sum_rpow_le Finset.univ (fun i ↦ ‖F i x.1‖)
            (fun _ _ ↦ norm_nonneg _) (by positivity) (by linarith)) (Real.rpow_nonneg (hG₀ _) _)
    _ = (∫⁻ ω, L ω ∂μ)*(∫⁻ v, K v ∂ν) := lintegral_prod_mul hL.aemeasurable hK.aemeasurable
    _ = _ := by
      have hSum : (∫⁻ ω, ∑ i, scalarSquarePower p (F i ω) ∂μ) =
          ∑ i, ∫⁻ ω, scalarSquarePower p (F i ω) ∂μ :=
        lintegral_finsetSum Finset.univ (fun i _ ↦
          (show Measurable (fun ω ↦ scalarSquarePower p (F i ω)) from
            (measurable_scalarSquarePower p).comp (hF i)))
      exact congrArg (·*(∫⁻ v, K v ∂ν)) hSum

end NHBandPoisson
