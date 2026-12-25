module

public import NHBandPoisson.CrossoverArcBridgeIncrementVariance
public import NHBandPoisson.CrossoverRankOneRegularLimitIntegral

/-! The positive/phase cancellation for arbitrary finite bridge words,
with a uniform absolute moment for pairwise disjoint increments. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcBridgeIncrementSum {I : Type*} [Fintype I] (a b : I→unitInterval) (f : P) : ℝ :=
  ∑ i, (f (b i)-f (a i))

theorem hasLaw_crossoverArcBridgeIncrementSum {I : Type*} [Fintype I]
    {T : ℝ} (hT : 0≤T) (a b : I→unitInterval) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let v := (variance (crossoverArcBridgeIncrementSum a b) μ).toNNReal
    HasLaw (crossoverArcBridgeIncrementSum a b) (gaussianReal 0 v) μ := by
  intro μ v
  let L : P→L[ℝ]ℝ := ∑ i, (ContinuousMap.evalCLM ℝ (b i)-ContinuousMap.evalCLM ℝ (a i))
  have hL : ⇑L=crossoverArcBridgeIncrementSum a b := by
    funext f
    simp [L, crossoverArcBridgeIncrementSum]
  let : IsGaussian μ := isGaussian_crossoverBrownianBridgePathLaw T
  have hMean : ∫ f, L f ∂μ = 0 := by
    let X (i : I) (f : P) := f (b i)-f (a i)
    have hInt (s : unitInterval) : Integrable (fun f : P ↦ f s) μ :=
      ((IsGaussian.memLp_two_id (μ:=μ)).continuousLinearMap_comp
        (ContinuousMap.evalCLM ℝ s)).integrable (by norm_num)
    have hX (i : I) : Integrable (X i) μ := (hInt (b i)).sub (hInt (a i))
    rw [hL]
    change (∫ f, ∑ i, X i f ∂μ)=0
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hX i)]
    simp only [X, integral_sub (hInt _) (hInt _), μ, integral_crossoverBrownianBridge_eval hT,
      sub_self, Finset.sum_const_zero]
  refine ⟨hL ▸ L.continuous.measurable.aemeasurable, ?_⟩
  rw [← hL, IsGaussian.map_eq_gaussianReal, hMean]
  rw [hL]

theorem integral_crossoverArcBridgeIncrementSum_balanced {I : Type*} [Fintype I]
    {T : ℝ} (hT : 0≤T) (a b : I→unitInterval) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let S := crossoverArcBridgeIncrementSum a b
    (∫ f : P×P, Complex.exp ((S f.1:ℂ)-Complex.I*(S f.2:ℂ)) ∂μ.prod μ)=1 := by
  intro μ S
  let v := (variance S μ).toNNReal
  let ν := gaussianReal 0 v
  let g (f : P) := -S f
  have hLaw : HasLaw S ν μ := hasLaw_crossoverArcBridgeIncrementSum hT a b
  have hS : Measurable S := Finset.measurable_fun_sum _ fun i _ ↦
    ((continuous_eval_const (b i)).sub (continuous_eval_const (a i))).measurable
  have hg : Measurable g := hS.neg
  have hNeg : μ.map g=ν := by
    have h := Measure.map_map (μ:=μ) continuous_neg.measurable hS
    change (μ.map S).map (fun x : ℝ ↦ -x)=μ.map g at h
    rw [← h, hLaw.map_eq, gaussianReal_map_neg, neg_zero]
  let F (x : ℝ×ℝ) := Complex.exp (-(x.1:ℂ)+Complex.I*(x.2:ℂ))
  have hF : Continuous F := by fun_prop
  calc
    _ = ∫ x : ℝ×ℝ, F x ∂(μ.prod μ).map (Prod.map g g) := by
      rw [integral_map (hg.prodMap hg).aemeasurable hF.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with f
      change Complex.exp ((S f.1:ℂ)-Complex.I*(S f.2:ℂ)) =
        Complex.exp (-((-S f.1:ℝ):ℂ)+Complex.I*((-S f.2:ℝ):ℂ))
      simp only [Complex.ofReal_neg, neg_neg, mul_neg, sub_eq_add_neg]
    _ = ∫ x : ℝ×ℝ, F x ∂ν.prod ν := by rw [← Measure.map_prod_map _ _ hg hg, hNeg]
    _ = 1 := integral_crossoverCubicGaussian_exponential v

theorem integral_norm_crossoverArcBridgeIncrementSum_balanced_le {I : Type*} [Fintype I]
    {T : ℝ} (hT : 0≤T) (a b : I→unitInterval) (hab : ∀ i, (a i:ℝ)≤b i)
    (hsep : ∀ i j, i≠j → (b i:ℝ)≤a j ∨ (b j:ℝ)≤a i) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let S := crossoverArcBridgeIncrementSum a b
    (∫ f : P×P, ‖Complex.exp ((S f.1:ℂ)-Complex.I*(S f.2:ℂ))‖ ∂μ.prod μ) ≤
      Real.exp (T/8) := by
  intro μ S
  let v := (variance S μ).toNNReal
  have hLaw : HasLaw S (gaussianReal 0 v) μ :=
    hasLaw_crossoverArcBridgeIncrementSum hT a b
  have hExp : (∫ f, Real.exp (S f) ∂μ)=Real.exp ((v:ℝ)/2) := by
    simpa only [mgf,one_mul,mul_one,zero_mul,zero_add,one_pow] using mgf_gaussianReal hLaw (1:ℝ)
  have hv : (v:ℝ) ≤ T/4 := by
    change ((variance S μ).toNNReal:ℝ) ≤ T/4
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
    exact variance_crossoverBrownianBridge_disjoint_increment_sum_le hT a b hab hsep
  have hPoint (f : P×P) :
      ‖Complex.exp ((S f.1:ℂ)-Complex.I*(S f.2:ℂ))‖=Real.exp (S f.1)*1 := by
    simp [Complex.norm_exp, Complex.sub_re, Complex.mul_re]
  simp only [hPoint]
  rw [integral_prod_mul (fun f : P ↦ Real.exp (S f)) (fun _ : P ↦ (1:ℝ)),
    integral_const, probReal_univ, one_smul, mul_one, hExp]
  exact Real.exp_le_exp.mpr (by linarith)

end NHBandPoisson
