module

public import NHBandPoisson.GinibreScalarMomentJoin

/-! Quantitative combinations of the scalar determinant's measured envelopes. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem lintegral_pow_const_mul_ginibre (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ)
    (ha : 0≤a) (p : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((a*f x)^p) ∂μ)=ENNReal.ofReal (a^p)*∫⁻ x, ENNReal.ofReal ((f x)^p) ∂μ := by
  simp_rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg ha _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

set_option maxHeartbeats 2600000 in
theorem lintegral_pow_ginibreScalarExtensiveEnvelope_le (μ : Measure Ω) (u E : Ω → ℝ)
    (hu : Measurable u) (hE : Measurable E) (hE₀ : ∀ x, 0≤E x)
    {C r R t : ℝ} (hC : 0≤C) (hr : 0≤r) (hR : 0≤R) (ht : 0≤t) (ht₁ : t≤1) (hr₁ : r≤R*t)
    (p : ℕ) {A B M : ℝ≥0∞} (hM : μ Set.univ≤M)
    (hU : (∫⁻ x, ENNReal.ofReal (|u x|^p) ∂μ)≤A*(ENNReal.ofReal t)^p)
    (hW : (∫⁻ x, ENNReal.ofReal ((E x)^p) ∂μ)≤B*(ENNReal.ofReal t)^(2*p)) :
    let c := ENNReal.ofReal ((2:ℝ)^p)
    (∫⁻ x, ENNReal.ofReal ((|u x|+C*(r+E x))^p) ∂μ)≤
      c*(A+ENNReal.ofReal (C^p)*c*(ENNReal.ofReal (R^p)*M+B))*(ENNReal.ofReal t)^p := by
  intro c
  let t' := ENNReal.ofReal t
  let e (x : Ω) := C*(r+E x)
  have hU' : Measurable (fun x ↦ |u x|) := continuous_abs.measurable.comp hu
  have he : Measurable e := (hE.const_add r).const_mul C
  have he₀ (x : Ω) : 0≤e x := mul_nonneg hC (add_nonneg hr (hE₀ x))
  have hR' : (∫⁻ _ : Ω, ENNReal.ofReal (r^p) ∂μ)≤(ENNReal.ofReal (R^p)*M)*t'^p := by
    rw [lintegral_const]
    have hP := pow_le_pow_left₀ hr hr₁ p
    rw [mul_pow] at hP
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hP) hM).trans_eq ?_
    rw [ENNReal.ofReal_mul (pow_nonneg hR _),ENNReal.ofReal_pow ht]
    unfold t'
    ring
  have hE' : (∫⁻ x, ENNReal.ofReal ((E x)^p) ∂μ)≤B*t'^p := by
    refine hW.trans (mul_le_mul' le_rfl ?_)
    rw [Nat.mul_comm 2 p,pow_mul,sq]
    exact mul_le_of_le_one_right' (pow_le_one₀ (zero_le : 0≤ENNReal.ofReal t) (ENNReal.ofReal_le_one.mpr ht₁))
  have hRem : (∫⁻ x, ENNReal.ofReal ((e x)^p) ∂μ)≤
      ENNReal.ofReal (C^p)*c*(ENNReal.ofReal (R^p)*M+B)*t'^p := by
    unfold e
    rw [lintegral_pow_const_mul_ginibre μ _ C hC p]
    have hS := lintegral_pow_add_ginibre_le μ (fun _ ↦ r) E measurable_const hE (fun _ ↦ hr) hE₀ p
    refine (mul_le_mul' le_rfl (hS.trans (mul_le_mul' le_rfl (add_le_add hR' hE')))).trans_eq ?_
    ring
  refine (lintegral_pow_add_ginibre_le μ (fun x ↦ |u x|) e hU' he (fun _ ↦ abs_nonneg _) he₀ p).trans ?_
  exact (mul_le_mul' le_rfl (add_le_add hU hRem)).trans_eq (by ring)

set_option maxHeartbeats 2300000 in
theorem lintegral_exp_ginibreScalarExtensiveEnvelope_le (μ : Measure Ω) (u E : Ω → ℝ)
    (hu : Measurable u) (hE : Measurable E) {C r R a : ℝ} (hC : 0≤C) (ha : 0≤a) (hr : r≤R)
    {U T : ℝ≥0∞} (hU : (∫⁻ x, ENNReal.ofReal (Real.exp ((2*a)*|u x|)) ∂μ)≤U)
    (hT : (∫⁻ x, ENNReal.ofReal (Real.exp ((2*a*C)*E x)) ∂μ)≤T) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*(|u x|+C*(r+E x)))) ∂μ)≤
      U^(1/2:ℝ)*(ENNReal.ofReal (Real.exp (2*a*C*R))*T)^(1/2:ℝ) := by
  let e (x : Ω) := C*(r+E x)
  have hU' : Measurable (fun x ↦ |u x|) := continuous_abs.measurable.comp hu
  have he : Measurable e := (hE.const_add r).const_mul C
  have hE' : (∫⁻ x, ENNReal.ofReal (Real.exp ((2*a)*e x)) ∂μ)≤ENNReal.ofReal (Real.exp (2*a*C*R))*T := by
    have heq (x : Ω) : ENNReal.ofReal (Real.exp ((2*a)*e x))=
      ENNReal.ofReal (Real.exp (2*a*C*r))*ENNReal.ofReal (Real.exp ((2*a*C)*E x)) := by
      unfold e
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← mul_add,← mul_assoc]
    simp only [heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr (by positivity)))) hT
  exact (lintegral_exp_add_ginibre_le μ (fun x ↦ |u x|) e hU' he a).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hU (by norm_num)) (ENNReal.rpow_le_rpow hE' (by norm_num)))

set_option maxHeartbeats 2400000 in
theorem lintegral_pow_ginibreScalarJacobiEnvelope_le (μ : Measure Ω) (E f g : Ω → ℝ)
    (hE : Measurable E) (hf : Measurable f) (hg : Measurable g)
    (hE₀ : ∀ x, 0≤E x) (hf₀ : ∀ x, 0≤f x) (hg₀ : ∀ x, 0≤g x)
    {C : ℝ} (hC : 0≤C) (p : ℕ) {t A B D : ℝ≥0∞}
    (hpE : (∫⁻ x, ENNReal.ofReal ((E x)^p) ∂μ)≤A*t^(2*p))
    (hpf : (∫⁻ x, ENNReal.ofReal ((f x)^(2*p)) ∂μ)≤B*t^(2*p))
    (hpg : (∫⁻ x, ENNReal.ofReal ((g x)^(2*p)) ∂μ)≤D*t^(2*p)) :
    let c := ENNReal.ofReal ((2:ℝ)^(2*p))
    (∫⁻ x, ENNReal.ofReal ((C*(Real.sqrt (E x)+f x+g x))^(2*p)) ∂μ)≤
      ENNReal.ofReal (C^(2*p))*c*(c*(A+B)+D)*t^(2*p) := by
  intro c
  let r (x : Ω) := Real.sqrt (E x)
  have hr : Measurable r := Real.continuous_sqrt.measurable.comp hE
  have hr₀ (x : Ω) : 0≤r x := Real.sqrt_nonneg _
  have hrp : (∫⁻ x, ENNReal.ofReal ((r x)^(2*p)) ∂μ)≤A*t^(2*p) := by
    have hEq (x : Ω) : (r x)^(2*p)=(E x)^p := by rw [pow_mul,show (r x)^2=E x from Real.sq_sqrt (hE₀ x)]
    simp only [hEq]
    exact hpE
  have h₂ := lintegral_pow_add_ginibre_le μ r f hr hf hr₀ hf₀ (2*p)
  have h₃ := lintegral_pow_add_ginibre_le μ (fun x ↦ r x+f x) g (hr.add hf) hg
    (fun x ↦ add_nonneg (hr₀ x) (hf₀ x)) hg₀ (2*p)
  rw [lintegral_pow_const_mul_ginibre μ _ C hC (2*p)]
  refine (mul_le_mul' le_rfl (h₃.trans (mul_le_mul' le_rfl
    (add_le_add (h₂.trans (mul_le_mul' le_rfl (add_le_add hrp hpf))) hpg)))).trans_eq ?_
  ring

end NHBandPoisson
