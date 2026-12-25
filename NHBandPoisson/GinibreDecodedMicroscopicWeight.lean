module

public import NHBandPoisson.GinibreAngularAbsoluteLikelihood
public import NHBandPoisson.GinibreMicroscopicExponentialError
public import NHBandPoisson.GinibreScalarReferenceMarginals

/-! The absolute microscopic insertion can be absorbed in the
angular reference weight. Its second moment follows from the two
fourth exponential moments on the same decoded chart. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem ginibreMarkedAngularAbsoluteLikelihood_eq {Ω : Type*} [MeasurableSpace Ω]
    (c u ψ : Ω→ℝ) (g : Ω→ℂ) (x : Ω) (hc : 0≤c x) :
    ‖((c x:ℂ)*ginibreComplexAngularMultiplier (u x) (ψ x))*Complex.exp (g x)‖ₑ=
      ginibreAngularAbsoluteLikelihood c (fun y ↦ u y+(g y).re) x := by
  rw [enorm_mul,← ofReal_norm,ofReal_norm_ginibreCutoffAngularMultiplier c u ψ x hc,← ofReal_norm,
    Complex.norm_exp]
  unfold ginibreAngularAbsoluteLikelihood
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_nonneg _)),Real.exp_add,mul_assoc]

set_option maxHeartbeats 3700000 in
theorem lintegral_sq_ginibreMarkedAngularAbsoluteLikelihood_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (S : Set Ω) (hS : MeasurableSet S)
    (c u : Ω→ℝ) (r : Ω→ℂ) (A : ℂ) (hu : Measurable u) (hr : Measurable r)
    (hc : ∀ x,c x∈Icc (0:ℝ) 1) (hOff : ∀ x∉S,c x=0)
    {B : ℝ} (_hB : 0≤B)
    (hu₄ : (∫⁻ x,ENNReal.ofReal (Real.exp (4*|u x|)) ∂ν)≤ENNReal.ofReal B)
    (hr₄ : (∫⁻ x in S,ENNReal.ofReal (Real.exp (4*‖r x‖)) ∂ν)≤ENNReal.ofReal B) :
    (∫⁻ x,ginibreAngularAbsoluteLikelihood c (fun y ↦ u y+(A+r y).re) x ^ 2 ∂ν)≤
      ENNReal.ofReal (Real.exp (2*A.re)*B) := by
  let w := ginibreAngularAbsoluteLikelihood c (fun y ↦ u y+(A+r y).re)
  let f (x : Ω) := ENNReal.ofReal (Real.exp (2*|u x|))
  let g (x : Ω) := ENNReal.ofReal (Real.exp (2*‖r x‖))
  have hu' : Measurable (fun x ↦ |u x|) := by simpa only [Real.norm_eq_abs] using hu.norm
  have hf : Measurable f := (Real.measurable_exp.comp (hu'.const_mul 2)).ennreal_ofReal
  have hg : Measurable g := (Real.measurable_exp.comp (hr.norm.const_mul 2)).ennreal_ofReal
  have he (x : Ω) : w x ^ 2= S.indicator (fun y ↦ w y ^ 2) x := by
    by_cases hx : x∈S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      unfold w ginibreAngularAbsoluteLikelihood
      rw [hOff x hx,zero_mul,ENNReal.ofReal_zero,zero_pow (by decide : (2:ℕ)≠0)]
  simp only [← show (fun x ↦ w x ^ 2) = fun x ↦
    ginibreAngularAbsoluteLikelihood c (fun y ↦ u y+(A+r y).re) x ^ 2 from rfl]
  rw [funext he,lintegral_indicator hS]
  have hPt (x : Ω) : w x ^ 2≤ENNReal.ofReal (Real.exp (2*A.re))*(f x*g x) := by
    unfold w ginibreAngularAbsoluteLikelihood f g
    rw [← ENNReal.ofReal_pow (mul_nonneg (hc x).1 (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ (mul_nonneg (hc x).1 (Real.exp_nonneg _))
      (mul_le_of_le_one_left (Real.exp_nonneg _) (hc x).2) 2).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hU := le_abs_self (u x)
    have hR := Complex.re_le_norm (r x)
    simp only [Complex.add_re,Nat.cast_ofNat]
    linarith only [hU,hR]
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict S) h₂ hf.aemeasurable hg.aemeasurable
  have hCS' : (∫⁻ x in S,f x*g x ∂ν)≤
      (∫⁻ x in S,f x ^ 2 ∂ν)^(1/2:ℝ)*(∫⁻ x in S,g x ^ 2 ∂ν)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,← one_div,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using hCS
  have hF : (∫⁻ x in S,f x ^ 2 ∂ν)≤ENNReal.ofReal B := by
    unfold f
    simp_rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    have hTwo (x : Ω) : ((2:ℕ):ℝ)*(2*|u x|)=4*|u x| := by push_cast; ring
    simp_rw [hTwo]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hu₄
  have hG : (∫⁻ x in S,g x ^ 2 ∂ν)≤ENNReal.ofReal B := by
    unfold g
    simp_rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    have hTwo (x : Ω) : ((2:ℕ):ℝ)*(2*‖r x‖)=4*‖r x‖ := by push_cast; ring
    simpa only [hTwo] using hr₄
  have hSqrt : (ENNReal.ofReal B)^(1/2:ℝ)*(ENNReal.ofReal B)^(1/2:ℝ)=ENNReal.ofReal B := by
    rw [← ENNReal.rpow_add_of_nonneg (1/2) (1/2) (by norm_num) (by norm_num),
      show (1/2:ℝ)+1/2=1 by norm_num,ENNReal.rpow_one]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hBound := hCS'.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow hF (by norm_num : 0≤(1/2:ℝ)))
    (ENNReal.rpow_le_rpow hG (by norm_num : 0≤(1/2:ℝ))))
  rw [hSqrt] at hBound
  exact (mul_le_mul' le_rfl hBound).trans_eq (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm

set_option maxHeartbeats 4100000 in
theorem integrable_and_lintegral_enorm_sub_one_ginibreDecodedMicroscopicWeight
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (S : Set Ω) (hS : MeasurableSet S)
    (c u ψ : Ω→ℝ) (r : Ω→ℂ)
    (hcM : Measurable c) (hu : Measurable u) (hψ : Measurable ψ) (hr : Measurable r)
    (hc : ∀ x,c x∈Icc (0:ℝ) 1) (hOff : ∀ x∉S,c x=0)
    {B h : ℝ} (hB : 0≤B) (hh : 0<h)
    (hu₄ : (∫⁻ x,ENNReal.ofReal (Real.exp (4*|u x|)) ∂ν)≤ENNReal.ofReal B)
    (hr₂ : (∫⁻ x in S,ENNReal.ofReal (‖r x‖^2) ∂ν)≤ENNReal.ofReal (B*h^2))
    (hr₄ : (∫⁻ x in S,ENNReal.ofReal (Real.exp (4*‖r x‖)) ∂ν)≤ENNReal.ofReal B) :
    let M (x : Ω) := (c x:ℂ)*ginibreComplexAngularMultiplier (u x) (ψ x)
    let M' (x : Ω) := M x*Complex.exp (r x)
    let u' (x : Ω) := u x+(r x).re
    let ψ' (x : Ω) := ψ x+(r x).im
    (∀ x,M' x=(c x:ℂ)*ginibreComplexAngularMultiplier (u' x) (ψ' x)) ∧
    (∫⁻ x,ginibreAngularAbsoluteLikelihood c u' x ^ 2 ∂ν)≤ENNReal.ofReal B ∧
    Integrable M' ν ∧
    (∫⁻ x,‖M' x‖ₑ ∂ν)≤(ENNReal.ofReal B)^(1/2:ℝ) ∧
    (∫⁻ x,‖M' x-1‖ₑ ∂ν)≤ENNReal.ofReal (3*B*h)+(∫⁻ x,‖M x-1‖ₑ ∂ν) := by
  intro M M' u' ψ'
  have hSplit (x : Ω) : M' x=(c x:ℂ)*ginibreComplexAngularMultiplier (u' x) (ψ' x) := by
    unfold M' M ginibreComplexAngularMultiplier u' ψ'
    rw [mul_assoc,← Complex.exp_add,Complex.ofReal_add,Complex.ofReal_add]
    congr 2
    calc
      _ = ((u x:ℂ)+Complex.I*(ψ x:ℂ))+((r x).re+Complex.I*(r x).im) := by
        rw [mul_comm Complex.I ((r x).im:ℂ),Complex.re_add_im]
      _ = _ := by ring
  have hM : Measurable M :=
    (Complex.measurable_ofReal.comp hcM).mul
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hu).add
        ((Complex.measurable_ofReal.comp hψ).const_mul Complex.I)))
  have hM' : Measurable M' := hM.mul (Complex.measurable_exp.comp hr)
  let w := ginibreAngularAbsoluteLikelihood c u'
  have hw : Measurable w := measurable_ginibreAngularAbsoluteLikelihood c u' hcM
    (hu.add (Complex.measurable_re.comp hr))
  have hSquare : (∫⁻ x,w x ^ 2 ∂ν)≤ENNReal.ofReal B := by
    simpa only [Complex.zero_re,zero_add,mul_zero,Real.exp_zero,one_mul] using
      (lintegral_sq_ginibreMarkedAngularAbsoluteLikelihood_le ν S hS c u r 0 hu hr hc hOff hB hu₄ hr₄)
  have hwM (x : Ω) : ‖M' x‖ₑ=w x :=
    ginibreMarkedAngularAbsoluteLikelihood_eq c u ψ r x (hc x).1
  have hL : (∫⁻ x,w x ∂ν)≤(ENNReal.ofReal B)^(1/2:ℝ) := by
    rw [← Measure.restrict_univ (μ:=ν),← withDensity_apply _ MeasurableSet.univ]
    exact (ginibreScalarAngularAbsoluteMass_le ν prob_le_one w hw).trans
      (ENNReal.rpow_le_rpow hSquare (by norm_num))
  have hFinite : HasFiniteIntegral M' ν := by
    rw [hasFiniteIntegral_iff_enorm,show (fun x ↦ ‖M' x‖ₑ)=w from funext hwM]
    exact hL.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  refine ⟨hSplit,hSquare,⟨hM'.aestronglyMeasurable,hFinite⟩,?_,?_⟩
  · simpa only [hwM] using hL
  · have hmBound (x : Ω) : ‖M x‖≤Real.exp |u x| := by
      unfold M ginibreComplexAngularMultiplier
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hc x).1,Complex.norm_exp]
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      exact (mul_le_of_le_one_left (Real.exp_nonneg _) (hc x).2).trans (Real.exp_le_exp.mpr (le_abs_self _))
    let d (x : Ω) := ‖M x*(Complex.exp (r x)-1)‖ₑ
    have hd (x : Ω) : ‖M' x-M x‖ₑ=d x := by unfold d M'; rw [mul_sub,mul_one]
    have hRestrict (x : Ω) : d x=S.indicator d x := by
      by_cases hx : x∈S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        simp only [d,M,hOff x hx,Complex.ofReal_zero,zero_mul,enorm_zero]
    have hD : (∫⁻ x,d x ∂ν)≤ENNReal.ofReal (3*B*h) := by
      rw [funext hRestrict,lintegral_indicator hS]
      have hU : (∫⁻ x in S,ENNReal.ofReal (Real.exp (4*|u x|)) ∂ν)≤ENNReal.ofReal B :=
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans hu₄
      have he := lintegral_weighted_microscopic_exponential_error_le (ν.restrict S) u r hu hr
        0 M hmBound hh hB hB hB hr₂ hr₄ hU
      change (∫⁻ x in S,‖M x*(Complex.exp (r x)-1)‖ₑ ∂ν)≤_
      simpa only [← ofReal_norm,Complex.zero_re,Real.exp_zero,one_mul,zero_add,Complex.exp_zero,
        show B+B+B=3*B by ring] using he
    have hPt (x : Ω) : ‖M' x-1‖ₑ≤d x+‖M x-1‖ₑ := by
      rw [← hd,← edist_eq_enorm_sub,← edist_eq_enorm_sub,← edist_eq_enorm_sub]
      exact edist_triangle _ _ _
    refine (lintegral_mono hPt).trans ?_
    have hE : Measurable (fun x : Ω ↦ ‖M x-1‖ₑ) := (hM.sub measurable_const).enorm
    rw [lintegral_add_right _ hE]
    exact add_le_add hD le_rfl
  
end NHBandPoisson
