module

public import NHBandPoisson.ReciprocalGaussianLaplaceDensity
public import NHBandPoisson.LaplaceGammaPowerKernel

/-! A fractional gamma kernel convolved with the reciprocal Gaussian
has a positive formula with its small-value exponential factored out. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def reciprocalGaussianGammaKernel (b : ℝ) : ℝ → ℝ≥0∞ :=
  nonnegativeRealConvolution volume (fun y ↦ ENNReal.ofReal (reciprocalGaussianDensity b y))
    (gammaPowerKernel (3/4))

theorem measurable_reciprocalGaussianGammaKernel (b : ℝ) :
    Measurable (reciprocalGaussianGammaKernel b) :=
  measurable_nonnegativeRealConvolution (measurable_reciprocalGaussianDensity b).ennreal_ofReal
    (measurable_gammaPowerKernel _)

theorem reciprocalGaussianGammaKernel_eq_zero_of_nonpos {b x : ℝ} (hx : x ≤ 0) :
    reciprocalGaussianGammaKernel b x = 0 := by
  unfold reciprocalGaussianGammaKernel nonnegativeRealConvolution
  trans ∫⁻ _y : ℝ, (0:ℝ≥0∞)
  · apply lintegral_congr
    intro y
    change ENNReal.ofReal (reciprocalGaussianDensity b y)*gammaPowerKernel (3/4) (x-y) = 0
    by_cases hy : 0 < y
    · have hxy : ¬0 < x-y := by linarith
      rw [gammaPowerKernel,ite_eq_right hxy,mul_zero]
    · rw [reciprocalGaussianDensity,ite_eq_right hy,ENNReal.ofReal_zero,zero_mul]
  · exact lintegral_zero

theorem lintegral_realLaplaceWeight_mul_reciprocalGaussianGammaKernel {b u : ℝ}
    (hb : 0 < b) (hu : 0 < u) :
    (∫⁻ x, realLaplaceWeight u x*reciprocalGaussianGammaKernel b x) =
      ENNReal.ofReal (Real.exp (-2*b*Real.sqrt u)*(1/u)^(3/4:ℝ)) := by
  unfold reciprocalGaussianGammaKernel
  rw [lintegral_realLaplaceWeight_mul_nonnegativeRealConvolution volume
    (measurable_reciprocalGaussianDensity b).ennreal_ofReal (measurable_gammaPowerKernel _),
    lintegral_realLaplaceWeight_mul_gammaPowerKernel (by norm_num) hu]
  have hE (x : ℝ) : realLaplaceWeight u x*ENNReal.ofReal (reciprocalGaussianDensity b x) =
      ENNReal.ofReal (Real.exp (-u*x)*reciprocalGaussianDensity b x) :=
    (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  simp_rw [hE]
  obtain ⟨hI,h⟩ := integrable_and_integral_reciprocalGaussianDensity_laplace hb hu.le
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x ↦
      mul_nonneg (Real.exp_pos _).le (reciprocalGaussianDensity_nonneg hb.le x)),
    h,ENNReal.ofReal_mul (Real.exp_pos _).le]

def reciprocalGaussianGammaFactor (b x : ℝ) : ℝ :=
  b/(Real.sqrt Real.pi*Real.Gamma (3/4))*
    (∫ t in Ioi (0:ℝ), t^(-1/4:ℝ)*(1+x*t)^(-1/4:ℝ)*Real.exp (-b^2*t))

private theorem continuousOn_fractionalGammaFactorIntegrand {b x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun t : ℝ ↦ t^(-1/4:ℝ)*(1+x*t)^(-1/4:ℝ)*Real.exp (-b^2*t)) (Ioi 0) := by
  have hT : ContinuousOn (fun t : ℝ ↦ t^(-1/4:ℝ)) (Ioi 0) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t _ (Or.inl (show 0 < t from ht).ne')).continuousWithinAt
  have hD : ContinuousOn (fun t : ℝ ↦ (1+x*t)^(-1/4:ℝ)) (Ioi 0) := by
    intro t ht
    have h : ContinuousAt (fun y : ℝ ↦ 1+x*y) t := by fun_prop
    exact (h.rpow_const (Or.inl (by positivity [show 0 < t from ht]))).continuousWithinAt
  exact (hT.mul hD).mul (by fun_prop)

theorem integrableOn_fractionalGammaFactorIntegrand {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ t^(-1/4:ℝ)*(1+x*t)^(-1/4:ℝ)*Real.exp (-b^2*t)) (Ioi 0) := by
  have hI : IntegrableOn (fun t : ℝ ↦ t^(-1/4:ℝ)*Real.exp (-b^2*t)) (Ioi 0) := by
    simpa only [Real.rpow_one,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(-1/4:ℝ)) (b:=b^2) (by norm_num)
        zero_lt_one (sq_pos_of_pos hb)
  refine hI.mono' ((continuousOn_fractionalGammaFactorIntegrand (b:=b) hx).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have hD : 1 ≤ 1+x*t := le_add_of_nonneg_right (mul_nonneg hx ht.le)
  rw [Real.norm_of_nonneg (by positivity [ht.le,zero_le_one.trans hD])]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (Real.rpow_nonneg ht.le _) (Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num))) (Real.exp_pos _).le

private theorem fractionalGamma_jacobian_factor {x t D : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hD : 0 < D) :
    x^2/D^2/(Real.sqrt (x/D))^3*(x^2*t/D)^(-1/4:ℝ) = t^(-1/4:ℝ)*D^(-1/4:ℝ) := by
  have h₁ : 0 < x^2/D^2/(Real.sqrt (x/D))^3*(x^2*t/D)^(-1/4:ℝ) := by positivity
  have h₂ : 0 < t^(-1/4:ℝ)*D^(-1/4:ℝ) := by positivity
  apply Real.log_injOn_pos h₁ h₂
  simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_rpow,Real.log_sqrt]
  ring

set_option maxHeartbeats 5500000 in
theorem reciprocalGaussianGammaKernel_eq_of_pos {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    reciprocalGaussianGammaKernel b x =
      ENNReal.ofReal (Real.exp (-b^2/x)*reciprocalGaussianGammaFactor b x) := by
  let S := Ioi (0:ℝ)
  let I := Ioo (0:ℝ) x
  let D (t : ℝ) := 1+x*t
  let T (t : ℝ) := x/D t
  let T' (t : ℝ) := -x^2/(D t)^2
  let g := Real.Gamma (3/4)
  let C := Real.exp (-b^2/x)*(b/(Real.sqrt Real.pi*g))
  let F (y : ℝ) := reciprocalGaussianDensity b y*((x-y)^(-1/4:ℝ)/g)
  let H (t : ℝ) := t^(-1/4:ℝ)*(D t)^(-1/4:ℝ)*Real.exp (-b^2*t)
  have hD₁ (t : ℝ) (ht : t ∈ S) : 1 < D t := lt_add_of_pos_right _ (mul_pos hx ht)
  have hD (t : ℝ) (ht : t ∈ S) : 0 < D t := zero_lt_one.trans (hD₁ t ht)
  have hTI (t : ℝ) (ht : t ∈ S) : T t ∈ I := by
    refine ⟨div_pos hx (hD t ht),?_⟩
    exact (div_lt_iff₀ (hD t ht)).mpr (by linarith [mul_lt_mul_of_pos_left (hD₁ t ht) hx])
  have hDeriv (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt T (T' t) S t := by
    have hA := (hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).const_mul x)
    have h := (hasDerivAt_const t x).div hA (hD t ht).ne'
    change HasDerivAt T ((0*D t-x*(0+x*1))/(D t)^2) t at h
    have he : (0*D t-x*(0+x*1))/(D t)^2 = T' t := by unfold T'; ring
    rw [he] at h
    exact h.hasDerivWithinAt
  have hInj : InjOn T S := by
    intro s hs t ht he
    have hd := (div_eq_div_iff (hD s hs).ne' (hD t ht).ne').mp he
    have h := mul_left_cancel₀ hx.ne' hd
    unfold D at h
    exact (mul_left_cancel₀ hx.ne' (add_left_cancel h)).symm
  have hImage : T '' S = I := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact hTI t ht
    · intro hy
      have hy' : 0 < y ∧ y < x := hy
      let t := 1/y-1/x
      have ht : 0 < t := sub_pos.mpr (one_div_lt_one_div_of_lt hy'.1 hy'.2)
      refine ⟨t,ht,?_⟩
      apply (div_eq_iff (hD t ht).ne').mpr
      unfold D t
      field_simp [hx.ne',hy'.1.ne']
      ring
  have hVal (t : ℝ) (ht : t ∈ S) : |T' t| • F (T t) = C*H t := by
    have ht₀ : 0 < t := ht
    have htD := hD t ht
    have hy := hTI t ht
    have hDiff : x-T t = x^2*t/(D t) := by
      unfold T
      field_simp [htD.ne']
      unfold D
      ring
    have hExp : Real.exp (-b^2/T t) = Real.exp (-b^2/x)*Real.exp (-b^2*t) := by
      rw [← Real.exp_add]
      congr 1
      unfold T D
      field_simp [hx.ne',htD.ne'] <;> ring
    have hNeg : T' t < 0 := by
      unfold T'
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hx)) (sq_pos_of_pos htD)
    have hJ : x^2/(D t)^2/(Real.sqrt (T t))^3*(x-T t)^(-1/4:ℝ) = t^(-1/4:ℝ)*(D t)^(-1/4:ℝ) := by
      rw [hDiff]
      exact fractionalGamma_jacobian_factor hx ht₀ htD
    unfold F reciprocalGaussianDensity
    rw [ite_eq_left hy.1,abs_of_neg hNeg,show -T' t = x^2/(D t)^2 by unfold T'; ring,smul_eq_mul,hExp]
    calc
      _ = (Real.exp (-b^2/x)*(b/(Real.sqrt Real.pi*g)))*
          (x^2/(D t)^2/(Real.sqrt (T t))^3*(x-T t)^(-1/4:ℝ))*Real.exp (-b^2*t) := by ring
      _ = _ := by rw [hJ]; unfold C H; ring
  have hHI : IntegrableOn (fun t ↦ C*H t) S := (integrableOn_fractionalGammaFactorIntegrand hb hx.le).const_mul _
  have hFI : IntegrableOn F I := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f:=T) measurableSet_Ioi hDeriv hInj F
    rw [hImage] at h
    exact h.mpr (hHI.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hVal t ht).symm))
  have hCut : (fun y ↦ ENNReal.ofReal (reciprocalGaussianDensity b y)*gammaPowerKernel (3/4) (x-y)) =
      I.indicator (fun y ↦ ENNReal.ofReal (F y)) := by
    funext y
    by_cases hy : y ∈ I
    · have hxy : 0 < x-y := sub_pos.mpr hy.2
      rw [indicator_of_mem hy,gammaPowerKernel,ite_eq_left hxy,← ENNReal.ofReal_mul
        (reciprocalGaussianDensity_nonneg hb.le y)]
      norm_num [F,g]
    · rw [indicator_of_notMem hy]
      by_cases h : 0 < y
      · have hh : ¬0 < x-y := fun h' ↦ hy ⟨h,sub_pos.mp h'⟩
        rw [gammaPowerKernel,ite_eq_right hh,mul_zero]
      · rw [reciprocalGaussianDensity,ite_eq_right h,ENNReal.ofReal_zero,zero_mul]
  unfold reciprocalGaussianGammaKernel nonnegativeRealConvolution
  rw [hCut,lintegral_indicator measurableSet_Ioo,← ofReal_integral_eq_lintegral_ofReal hFI ?_]
  · have h := integral_image_eq_integral_abs_deriv_smul (f:=T) measurableSet_Ioi hDeriv hInj F
    rw [hImage] at h
    rw [h,setIntegral_congr_fun measurableSet_Ioi hVal,integral_const_mul]
    unfold reciprocalGaussianGammaFactor C H D g
    rw [mul_assoc]
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=x))] with y hy
    exact mul_nonneg (reciprocalGaussianDensity_nonneg hb.le y)
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _) (Real.Gamma_pos_of_pos (by norm_num)).le)

end NHBandPoisson
