module

public import NHBandPoisson.GinibreFrameJacobianPointwiseMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A centered first variation converts a Gaussian path-scale bound into an order-h mean error. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem ginibreJacobian_moments_of_centeredLog
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t ℓ S : Ω → ℝ} (ht : Measurable t) (hS : ∀ x, 0≤S x)
    (hℓ : Integrable ℓ μ) (hMean : ∫ x, ℓ x ∂μ = 0)
    {b c s K : ℝ} (hb : 0≤b) (hc : 0≤c) (hs : 0≤s) (hs' : s≤1)
    (hExp : Integrable (fun x ↦ Real.exp ((1+2*b)*S x)) μ)
    (hCap : (∫ x, Real.exp ((1+2*b)*S x) ∂μ)≤K)
    (hLog : ∀ x, |t x|≤b*(s*S x)) (hLin : ∀ x, |t x-ℓ x|≤c*(s*S x)^2) :
    Integrable (fun x ↦ Real.exp (t x)) μ ∧
      |(∫ x, Real.exp (t x) ∂μ)-1|≤2*(3*b^2+c)*K*s^2 ∧
      Integrable (fun x ↦ (Real.exp (t x)-1)^2) μ ∧
      (∫ x, (Real.exp (t x)-1)^2 ∂μ)≤2*b^2*K*s^2 := by
  let M (x : Ω) := Real.exp ((1+2*b)*S x)
  let X (x : Ω) := Real.exp (t x)
  let D (x : Ω) := X x-1-ℓ x
  let V (x : Ω) := (X x-1)^2
  let a := 2*(3*b^2+c)*s^2
  let d := 2*b^2*s^2
  have hX : Measurable X := Real.continuous_exp.measurable.comp ht
  have ha : 0≤a := by unfold a; positivity
  have hd : 0≤d := by unfold d; positivity
  have hXS (x : Ω) : X x≤M x := by
    apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ((hLog x).trans ?_)
    have h := mul_le_mul_of_nonneg_right hs' (hS x)
    have hg := mul_le_mul_of_nonneg_left h hb
    nlinarith only [hg,hS x,mul_nonneg hb (hS x)]
  have hXI : Integrable X μ := hExp.mono' hX.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hXS x)
  have hE (x : Ω) : (S x)^2*Real.exp (2*b*(s*S x))≤2*M x := by
    have hp := Real.pow_div_factorial_le_exp (S x) (hS x) 2
    have hP : (S x)^2≤2*Real.exp (S x) := by norm_num at hp; linarith only [hp]
    have hExpo : Real.exp (2*b*(s*S x))≤Real.exp (2*b*S x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs' (hS x)) (by positivity))
    calc
      _ ≤ (2*Real.exp (S x))*Real.exp (2*b*S x) :=
        mul_le_mul hP hExpo (Real.exp_nonneg _) (by positivity)
      _ = _ := by unfold M; rw [mul_assoc,← Real.exp_add]; congr 2; ring
  have hD (x : Ω) : |D x|≤a*M x := by
    have hSq : Real.exp (b*(s*S x))≤Real.exp (2*b*(s*S x)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hb (mul_nonneg hs (hS x))]
    calc
      |D x| ≤ (3*b^2+c)*(s*S x)^2*Real.exp (b*(s*S x)) :=
        abs_exp_sub_one_sub_linear_of_log_bounds (mul_nonneg hs (hS x)) hb hc (hLog x) (hLin x)
      _ ≤ (3*b^2+c)*(s*S x)^2*Real.exp (2*b*(s*S x)) :=
        mul_le_mul_of_nonneg_left hSq (by positivity)
      _ = ((3*b^2+c)*s^2)*((S x)^2*Real.exp (2*b*(s*S x))) := by ring
      _ ≤ ((3*b^2+c)*s^2)*(2*M x) := mul_le_mul_of_nonneg_left (hE x) (by positivity)
      _ = _ := by unfold a; ring
  have hV (x : Ω) : V x≤d*M x := by
    have hh : |X x-1|≤b*(s*S x)*Real.exp (b*(s*S x)) :=
      (abs_exp_sub_one_le_linear _).trans (mul_le_mul (hLog x)
        (Real.exp_le_exp.mpr (hLog x)) (Real.exp_nonneg _) (mul_nonneg hb (mul_nonneg hs (hS x))))
    have hhs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow,← Real.exp_nat_mul] at hhs
    calc
      V x≤(b*(s*S x))^2*Real.exp ((2:ℕ)*(b*(s*S x))) := hhs
      _ = (b^2*s^2)*((S x)^2*Real.exp (2*b*(s*S x))) := by push_cast; ring_nf
      _ ≤ (b^2*s^2)*(2*M x) := mul_le_mul_of_nonneg_left (hE x) (by positivity)
      _ = _ := by unfold d; ring
  have hDI : Integrable D μ := (hXI.sub (integrable_const _)).sub hℓ
  have hVI : Integrable V μ := (hExp.const_mul d).mono'
    ((hX.sub_const 1).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (by unfold V; positivity)]; exact hV x)
  refine ⟨hXI,?_,hVI,?_⟩
  · have hInt := integral_sub (hXI.sub (integrable_const 1)) hℓ
    change (∫ x, D x ∂μ)=(∫ x, X x-1 ∂μ)-(∫ x, ℓ x ∂μ) at hInt
    rw [integral_sub hXI (integrable_const 1),integral_const,probReal_univ,one_smul,hMean,sub_zero] at hInt
    have hD' : (∫ x, |D x| ∂μ)≤a*(∫ x, M x ∂μ) := by
      rw [← integral_const_mul]
      exact integral_mono hDI.abs (hExp.const_mul a) hD
    rw [← hInt]
    exact abs_integral_le_integral_abs.trans (hD'.trans
      ((mul_le_mul_of_nonneg_left hCap ha).trans_eq (by unfold a; ring)))
  · have hV' : (∫ x, V x ∂μ)≤d*(∫ x, M x ∂μ) := by
      rw [← integral_const_mul]
      exact integral_mono hVI (hExp.const_mul d) hV
    exact hV'.trans ((mul_le_mul_of_nonneg_left hCap hd).trans_eq (by unfold d; ring))

end NHBandPoisson
