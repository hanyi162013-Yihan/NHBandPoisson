module

public import NHBandPoisson.CrossoverArcAlternatingWindingKernel

/-! The absolute Gaussian moment of an alternating bridge word is
finite and its exact exponent is half the increment variance. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem continuous_crossoverArcBridgeIncrementSum {I : Type*} [Fintype I]
    (a b : I→unitInterval) : Continuous (crossoverArcBridgeIncrementSum a b) := by
  unfold crossoverArcBridgeIncrementSum
  exact continuous_finsetSum _ fun i _ ↦ (continuous_eval_const (b i)).sub (continuous_eval_const (a i))

theorem integrable_and_integral_norm_crossoverArcBridgeWord
    {I : Type*} [Fintype I] {T : ℝ} (hT : 0≤T) (a b : I→unitInterval) (z : ℂ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let S := crossoverArcBridgeIncrementSum a b
    let F (f : P×P) := Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+z)
    Integrable F (μ.prod μ) ∧
      (∫ f, ‖F f‖ ∂μ.prod μ)=Real.exp (variance S μ/2+z.re) := by
  intro μ S F
  have hS : Continuous S := continuous_crossoverArcBridgeIncrementSum a b
  let v := (variance S μ).toNNReal
  have hLaw : HasLaw S (gaussianReal 0 v) μ := hasLaw_crossoverArcBridgeIncrementSum hT a b
  have hExp : Integrable (fun f ↦ Real.exp (-S f)) μ := by
    have hG : Integrable (fun x : ℝ ↦ Real.exp (-x)) (gaussianReal 0 v) := by
      simpa only [neg_one_mul] using (integrable_exp_mul_gaussianReal (μ:=0) (v:=v) (-1))
    have hMeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-x)) (μ.map S) :=
      (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable
    have hG' : Integrable (fun x : ℝ ↦ Real.exp (-x)) (μ.map S) := hLaw.map_eq.symm ▸ hG
    exact (integrable_map_measure hMeas hLaw.aemeasurable).mp hG'
  have hF : Continuous F := by
    change Continuous (fun f : P×P ↦ Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+z))
    fun_prop
  have hPoint (f : P×P) : ‖F f‖=Real.exp (-S f.1)*Real.exp z.re := by
    simp only [F,Complex.norm_exp,Complex.add_re,Complex.neg_re,Complex.ofReal_re,
      Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,
      sub_zero,add_zero,Real.exp_add]
  have hI : Integrable (fun f : P×P ↦ Real.exp (-S f.1)*Real.exp z.re) (μ.prod μ) :=
    hExp.mul_prod (integrable_const _)
  refine ⟨hI.mono' hF.aestronglyMeasurable (.of_forall fun f ↦ (hPoint f).le),?_⟩
  have hMGF : (∫ f,Real.exp (-S f) ∂μ)=Real.exp (variance S μ/2) := by
    have h := mgf_gaussianReal hLaw (-1:ℝ)
    simp only [mgf,neg_one_mul,zero_mul,zero_add,neg_one_sq,mul_one] at h
    have hv : (v:ℝ)=variance S μ := Real.coe_toNNReal _ (variance_nonneg _ _)
    rw [hv] at h
    exact h
  simp_rw [hPoint]
  rw [integral_prod_mul (fun f : P ↦ Real.exp (-S f)) (fun _ : P ↦ Real.exp z.re),
    integral_const,probReal_univ,one_smul,hMGF,← Real.exp_add]

theorem integrable_and_integral_norm_crossoverArcBridgeWord_le
    {I : Type*} [Fintype I] {T : ℝ} (hT : 0≤T) (a b : I→unitInterval) (z : ℂ)
    (hab : ∀ i, (a i:ℝ)≤b i) (hsep : ∀ i j, i≠j → (b i:ℝ)≤a j ∨ (b j:ℝ)≤a i) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let S := crossoverArcBridgeIncrementSum a b
    let F (f : P×P) := Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+z)
    Integrable F (μ.prod μ) ∧ (∫ f, ‖F f‖ ∂μ.prod μ)≤Real.exp (T/8+z.re) := by
  intro μ S F
  obtain ⟨hI,hEq⟩ := integrable_and_integral_norm_crossoverArcBridgeWord hT a b z
  refine ⟨hI,hEq.le.trans (Real.exp_le_exp.mpr ?_)⟩
  have hVar := variance_crossoverBrownianBridge_disjoint_increment_sum_le hT a b hab hsep
  change variance (crossoverArcBridgeIncrementSum a b) μ≤T/4 at hVar
  change variance (crossoverArcBridgeIncrementSum a b) μ/2+z.re≤T/8+z.re
  linarith

theorem variance_crossoverArcBridgeIncrementSum_reverse {I : Type*} [Fintype I]
    (μ : Measure P) (a b : I→unitInterval) :
    variance (crossoverArcBridgeIncrementSum b a) μ=
      variance (crossoverArcBridgeIncrementSum a b) μ := by
  have h : crossoverArcBridgeIncrementSum b a = -(crossoverArcBridgeIncrementSum a b) := by
    funext f
    simp only [crossoverArcBridgeIncrementSum,Pi.neg_apply,← Finset.sum_neg_distrib,neg_sub]
  rw [h,variance_neg]

end NHBandPoisson
