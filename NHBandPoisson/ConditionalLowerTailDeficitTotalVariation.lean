module

public import NHBandPoisson.ConditionalLowerTailDeficitDensityEnvelope
public import NHBandPoisson.RealDensityTotalVariation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The first conditional-deficit density correction in L¹ and
the resulting sharp total-variation coefficient. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem integrableOn_pow_exp_decay {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t^k*Real.exp (-b*t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(k:ℝ)) (b:=b)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k]) zero_lt_one hb
  simpa only [Real.rpow_one,Real.rpow_natCast] using h

private theorem measurable_lowerTailDeficitDensityCorrection (β : ℝ) :
    Measurable (lowerTailDeficitDensityCorrection β) := by
  unfold lowerTailDeficitDensityCorrection
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private theorem integrableOn_deficitDensityCorrectionCore {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ β*(2*t-β*t^2)*Real.exp (-β*t)) (Ioi 0) := by
  have h := ((integrableOn_pow_exp_decay hβ 1).const_mul (2*β)).sub
    ((integrableOn_pow_exp_decay hβ 2).const_mul (β^2))
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  simp only [pow_one,Pi.sub_apply]
  ring

theorem integrable_lowerTailDeficitDensityCorrection {β : ℝ} (hβ : 0 < β) :
    Integrable (lowerTailDeficitDensityCorrection β) := by
  let D (t : ℝ) := β*(2*t-β*t^2)*Real.exp (-β*t)
  have he : lowerTailDeficitDensityCorrection β = (Ici 0).indicator D := by
    funext t
    by_cases ht : t ∈ Ici (0:ℝ)
    · rw [lowerTailDeficitDensityCorrection,ite_eq_left (show 0 ≤ t from ht),indicator_of_mem ht]
    · rw [lowerTailDeficitDensityCorrection,ite_eq_right (show ¬0 ≤ t from ht),indicator_of_notMem ht]
  rw [he]
  apply (integrable_indicator_iff measurableSet_Ici).mpr
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_deficitDensityCorrectionCore hβ

set_option maxHeartbeats 4500000 in
theorem integral_abs_lowerTailDeficitDensityCorrection {β : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ, |lowerTailDeficitDensityCorrection β t|) = (8/β)*Real.exp (-2) := by
  let A (t : ℝ) := β*t^2*Real.exp (-β*t)
  let D (t : ℝ) := β*(2*t-β*t^2)*Real.exp (-β*t)
  let q : ℝ := 2/β
  have hq : 0 ≤ q := by unfold q; positivity
  have hD (t : ℝ) : HasDerivAt A (D t) t := hasDerivAt_deficitDensityCorrectionPrimitive β t
  have hInt : IntegrableOn D (Ioi 0) := integrableOn_deficitDensityCorrectionCore hβ
  have hTop : Tendsto A atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2:ℕ):ℝ) β hβ).const_mul β
    simpa only [A,Real.rpow_natCast,mul_zero,neg_mul,mul_assoc] using h
  have hPos (t : ℝ) (ht : t ∈ Icc 0 q) : 0 ≤ D t := by
    have hqt : β*t ≤ 2 := by
      have h' := (le_div_iff₀ hβ).mp ht.2
      simpa only [mul_comm] using h'
    unfold D
    have h : 0 ≤ t*(2-β*t) := mul_nonneg ht.1 (sub_nonneg.mpr hqt)
    rw [show 2*t-β*t^2 = t*(2-β*t) by ring]
    positivity
  have hNeg (t : ℝ) (ht : t ∈ Ioi q) : D t ≤ 0 := by
    have hqt : 2 ≤ β*t := by
      have h' := (div_le_iff₀ hβ).mp (show q ≤ t from (show q < t from ht).le)
      simpa only [mul_comm] using h'
    have ht₀ := hq.trans (show q ≤ t from (show q < t from ht).le)
    unfold D
    have h : t*(2-β*t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₀ (sub_nonpos.mpr hqt)
    rw [show 2*t-β*t^2 = t*(2-β*t) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ.le h) (Real.exp_pos _).le
  have hEq : (fun t : ℝ ↦ |lowerTailDeficitDensityCorrection β t|) =
      (Ici 0).indicator (fun t ↦ |D t|) := by
    funext t
    by_cases ht : 0 ≤ t
    · rw [lowerTailDeficitDensityCorrection,ite_eq_left ht,
        indicator_of_mem (show t ∈ Ici 0 from ht)]
    · rw [lowerTailDeficitDensityCorrection,ite_eq_right ht,abs_zero,
        indicator_of_notMem (show t ∉ Ici 0 from ht)]
  have hI : IntervalIntegrable D volume 0 q := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq]
    exact hInt.mono_set fun _ hx ↦ hx.1
  have hA₀ : A 0 = 0 := by simp [A]
  have hLeft : (∫ t in 0..q, |D t|) = A q := by
    have hEq : (∫ t in 0..q, |D t|) = ∫ t in 0..q, D t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hq] at ht
      exact abs_of_nonneg (hPos t ht)
    rw [hEq,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq
      (fun t _ ↦ (hD t).continuousAt.continuousWithinAt) (fun t _ ↦ hD t) hI,
      hA₀,sub_zero]
  have hRight : (∫ t in Ioi q, |D t|) = A q := by
    have hEq : (∫ t in Ioi q, |D t|) = ∫ t in Ioi q, -D t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun t ht ↦ abs_of_nonpos (hNeg t ht)
    rw [hEq,integral_neg,integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hD t) (hInt.mono_set (Ioi_subset_Ioi hq)) hTop,zero_sub,neg_neg]
  have hIA : IntegrableOn (fun t ↦ |D t|) (Ioi 0) := hInt.abs
  rw [hEq,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    ← intervalIntegral.integral_interval_add_Ioi hIA (hIA.mono_set (Ioi_subset_Ioi hq)),
    hLeft,hRight]
  have hExp : -β*q = -2 := by unfold q; field_simp
  unfold A
  rw [hExp]
  unfold q
  field_simp
  ring

set_option maxHeartbeats 5200000 in
theorem tendsto_integral_lowerTailDeficitDensity_firstCorrection
    {f F : ℝ → ℝ} {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hf : Measurable f) (hf₀ : ∀ x ≤ 0, f x = 0)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*F x) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*F x-C)/x) (𝓝[>] (0:ℝ)) (𝓝 κ))
    (hDensitySlope : Tendsto (fun x : ℝ ↦ (x^2*Real.exp (β/x)*f x-β*C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (β*κ))) :
    let S (x t : ℝ) := (lowerTailDeficitDensity f (F x) x t-exponentialPDFReal β t)/x
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, |S x t-lowerTailDeficitDensityCorrection β t|)
        (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ ∫ t : ℝ, |S x t|) (𝓝[>] (0:ℝ)) (𝓝 ((8/β)*Real.exp (-2))) := by
  intro S
  let D := lowerTailDeficitDensityCorrection β
  obtain ⟨K,hK,hBound⟩ := eventually_abs_lowerTailDeficitDensity_correction_le
    hβ hC hf₀ hTail hSlope hDensitySlope
  let E (t : ℝ) := K*(1+t+t^2)*Real.exp (-(β/2)*t)
  let B := (Ici (0:ℝ)).indicator E
  have hB : Integrable B := by
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hHalf : 0 < β/2 := by positivity
    have h := (((integrableOn_pow_exp_decay hHalf 0).add
      (integrableOn_pow_exp_decay hHalf 1)).add
      (integrableOn_pow_exp_decay hHalf 2)).const_mul K
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [E,pow_zero,pow_one,one_mul,Pi.add_apply]
    ring
  have hPoint (t : ℝ) : Tendsto (fun x : ℝ ↦ S x t) (𝓝[>] (0:ℝ)) (𝓝 (D t)) :=
    tendsto_lowerTailDeficitDensity_firstCorrection hC hTail hSlope hDensitySlope t
  have hMeas (x : ℝ) : Measurable (S x) :=
    ((measurable_lowerTailDeficitDensity hf (F x) x).sub (measurable_exponentialPDFReal β)).div_const x
  have hAll : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ t : ℝ, |S x t| ≤ B t := by
    filter_upwards [hBound] with x hx t
    by_cases ht : 0 ≤ t
    · rw [show B t = E t from indicator_of_mem ht _]
      exact hx t ht
    · simp only [S,B,lowerTailDeficitDensity,exponentialPDFReal_eq_deficitKernel,ite_eq_right ht,
        sub_self,zero_div,abs_zero,indicator_of_notMem (show t ∉ Ici 0 from ht),le_refl]
  have hBlim (t : ℝ) : |D t| ≤ B t :=
    le_of_tendsto (hPoint t).abs (hAll.mono fun _ hx ↦ hx t)
  constructor
  · have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume)
      (F:=fun x t ↦ |S x t-D t|) (f:=fun _ : ℝ ↦ (0:ℝ)) (fun t ↦ 2*B t)
      (Eventually.of_forall fun x ↦
        (continuous_abs.measurable.comp
          ((hMeas x).sub (measurable_lowerTailDeficitDensityCorrection β))).aestronglyMeasurable)
      (hAll.mono fun x hx ↦ ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs,abs_abs]
        have h := abs_sub_le (S x t) 0 (D t)
        rw [sub_zero,zero_sub,abs_neg] at h
        exact h.trans ((add_le_add (hx t) (hBlim t)).trans_eq (by ring)))
      (hB.const_mul 2) (ae_of_all _ fun t ↦ by
        have h := ((hPoint t).sub (g:=fun _ : ℝ ↦ D t) tendsto_const_nhds).abs
        simpa only [sub_self,abs_zero] using h)
    simpa only [integral_zero] using h
  · rw [← integral_abs_lowerTailDeficitDensityCorrection hβ]
    exact tendsto_integral_filter_of_dominated_convergence (μ:=volume) B
      (Eventually.of_forall fun x ↦ (continuous_abs.measurable.comp (hMeas x)).aestronglyMeasurable)
      (hAll.mono fun x hx ↦ ae_of_all _ fun t ↦ by simpa only [Real.norm_eq_abs,abs_abs] using hx t)
      hB (ae_of_all _ fun t ↦ (hPoint t).abs)

theorem tendsto_tvDist_lowerTailDeficitLaw_exponential_div
    (μ : ProbabilityMeasure ℝ) {f : ℝ → ℝ} {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hf : Measurable f) (hfn : ∀ t, 0 ≤ f t) (hf₀ : ∀ x ≤ 0, f x = 0)
    (hμ : (μ : Measure ℝ) = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hPos : ∀ x > 0, 0 < (μ : Measure ℝ).real (Iic x))
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(μ : Measure ℝ).real (Iic x))
      (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*(μ : Measure ℝ).real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ))
    (hDensitySlope : Tendsto (fun x : ℝ ↦ (x^2*Real.exp (β/x)*f x-β*C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (β*κ))) :
    Tendsto (fun x : ℝ ↦
      tvDist (lowerTailDeficitLaw μ x : Measure ℝ) (exponentialLowerTailDeficitLimitLaw β hβ)/x)
      (𝓝[>] (0:ℝ)) (𝓝 ((8/β)*Real.exp (-2))) := by
  let F (x : ℝ) := (μ : Measure ℝ).real (Iic x)
  have h := (tendsto_integral_lowerTailDeficitDensity_firstCorrection hβ hC hf hf₀
    hTail hSlope hDensitySlope).2
  refine h.congr' ?_
  filter_upwards [show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin] with x hx
  let P := lowerTailDeficitLaw μ x
  let Q := exponentialLowerTailDeficitLimitLaw β hβ
  let a := lowerTailDeficitDensity f (F x) x
  let b := exponentialPDFReal β
  have ha (t : ℝ) : 0 ≤ a t := by
    unfold a lowerTailDeficitDensity
    split
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (hfn _)) (hPos x hx).le
    · exact le_rfl
  have hQ : (Q : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (b t)) := rfl
  have hTV := tvDist_eq_integral_abs_sub_of_withDensity_real
    (measurable_lowerTailDeficitDensity hf (F x) x) (measurable_exponentialPDFReal β)
    ha (exponentialPDFReal_nonneg hβ) (lowerTailDeficitLaw_eq_withDensity μ hf hμ hx (hPos x hx)) hQ
  change (∫ t, |(a t-b t)/x|) = tvDist (P : Measure ℝ) (Q : Measure ℝ)/x
  rw [hTV]
  simp only [abs_div,abs_of_pos hx]
  rw [integral_div]

end NHBandPoisson
