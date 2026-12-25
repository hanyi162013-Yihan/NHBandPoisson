module

public import NHBandPoisson.CrossoverArcBridgeWordIntegrability

/-! The Gaussian bridge word has exact moments at every integer power,
uniformly in the number of disjoint increments. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem integrable_and_integral_crossoverArcBridgeWord_norm_pow
    {I : Type*} [Fintype I] {T : ℝ} (hT : 0≤T) (a b : I→unitInterval) (z : ℂ) (k : ℕ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let S := crossoverArcBridgeIncrementSum a b
    let F (f : P×P) := ‖Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+z)‖^k
    Integrable F (μ.prod μ) ∧
      (∫ f,F f ∂μ.prod μ)=Real.exp (variance S μ/2*(k:ℝ)^2+(k:ℝ)*z.re) := by
  intro μ S F
  let v := (variance S μ).toNNReal
  have hLaw : HasLaw S (gaussianReal 0 v) μ := hasLaw_crossoverArcBridgeIncrementSum hT a b
  let g (x : ℝ) := Real.exp (-(k:ℝ)*x)
  have hg : Continuous g := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hI : Integrable (g ∘ S) μ := by
    have hG : Integrable g (gaussianReal 0 v) := integrable_exp_mul_gaussianReal _
    exact (integrable_map_measure hg.aestronglyMeasurable hLaw.aemeasurable).mp (hLaw.map_eq.symm ▸ hG)
  have hPoint (f : P×P) : F f=g (S f.1)*Real.exp ((k:ℝ)*z.re) := by
    change ‖Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+z)‖^k=_
    rw [Complex.norm_exp,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    ring
  rw [funext hPoint]
  refine ⟨hI.mul_prod (integrable_const _),?_⟩
  have hM : (∫ f,g (S f) ∂μ)=Real.exp (variance S μ/2*(k:ℝ)^2) := by
    have h := mgf_gaussianReal hLaw (-(k:ℝ))
    have hv : (v:ℝ)=variance S μ := Real.coe_toNNReal _ (variance_nonneg _ _)
    have hE : variance S μ*(k:ℝ)^2/2=variance S μ/2*(k:ℝ)^2 := by ring
    simpa only [mgf,zero_mul,zero_add,neg_sq,hv,g,hE] using h
  change (∫ f : P×P,(g ∘ S) f.1*Real.exp ((k:ℝ)*z.re) ∂μ.prod μ)=_
  rw [integral_prod_mul (g ∘ S) (fun _ : P ↦ Real.exp ((k:ℝ)*z.re)),integral_const,
    probReal_univ,one_smul]
  simp only [Function.comp_apply,hM,← Real.exp_add]

end NHBandPoisson
