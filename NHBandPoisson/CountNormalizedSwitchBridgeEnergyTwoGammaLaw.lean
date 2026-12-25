module

public import NHBandPoisson.PoissonSwitchBridgeEnergyQuadratureLimits
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaLaw

/-! A shifted sum of two independent gamma variables replaces the
omitted energy while matching its first five log-Laplace coefficients. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

theorem integral_exp_neg_mul_realShapeGamma_scale {a θ u : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hu : 0 ≤ u) :
    (∫ x, Real.exp (-u*x) ∂gammaMeasure a θ⁻¹) = Real.exp (-a*Real.log (1+u*θ)) := by
  have hp : 0 < 1+u*θ := by positivity
  have hR : θ⁻¹/(θ⁻¹+u) = (1+u*θ)⁻¹ := by
    have h : 0 < θ⁻¹+u := by positivity
    field_simp [hθ.ne',hp.ne',h.ne']
  rw [integral_exp_neg_mul_realShapeGamma ha (inv_pos.mpr hθ) hu,hR,
    Real.rpow_def_of_pos (inv_pos.mpr hp),Real.log_inv]
  congr 1
  ring

namespace PlanarPoissonSample

local notation "node" => poissonSwitchBridgeEnergyQuadratureNode
local notation "weight" => poissonSwitchBridgeEnergyQuadratureWeight
local notation "S" => poissonSwitchBridgeSineVariancePowerTail

def poissonSwitchBridgeEnergyTwoGammaShape (N : ℕ) (b : Bool) : ℝ :=
  weight N b/(2*(node N b)^2)

def poissonSwitchBridgeEnergyTwoGammaScale (N : ℕ) (b : Bool) : ℝ :=
  2*node N b

theorem poissonSwitchBridgeEnergyTwoGammaShape_pos (N : ℕ) (b : Bool) :
    0 < poissonSwitchBridgeEnergyTwoGammaShape N b :=
  div_pos (poissonSwitchBridgeEnergyQuadrature_weights_pos N b)
    (mul_pos (by norm_num) (sq_pos_of_pos (poissonSwitchBridgeEnergyQuadratureNode_pos N b)))

theorem poissonSwitchBridgeEnergyTwoGammaScale_pos (N : ℕ) (b : Bool) :
    0 < poissonSwitchBridgeEnergyTwoGammaScale N b :=
  mul_pos (by norm_num) (poissonSwitchBridgeEnergyQuadratureNode_pos N b)

theorem poissonSwitchBridgeEnergyTwoGammaShape_mul_scale (N : ℕ) (b : Bool) :
    poissonSwitchBridgeEnergyTwoGammaShape N b*poissonSwitchBridgeEnergyTwoGammaScale N b =
      weight N b/node N b := by
  unfold poissonSwitchBridgeEnergyTwoGammaShape poissonSwitchBridgeEnergyTwoGammaScale
  field_simp [(poissonSwitchBridgeEnergyQuadratureNode_pos N b).ne']

theorem poissonSwitchBridgeEnergyTwoGammaShape_mul_scale_pow (N : ℕ) (b : Bool) (j : ℕ) :
    poissonSwitchBridgeEnergyTwoGammaShape N b*(poissonSwitchBridgeEnergyTwoGammaScale N b)^(j+2) =
      (2:ℝ)^(j+1)*(weight N b*(node N b)^j) := by
  unfold poissonSwitchBridgeEnergyTwoGammaShape poissonSwitchBridgeEnergyTwoGammaScale
  rw [mul_pow,pow_add (node N b) j 2,pow_succ (2:ℝ) (j+1)]
  field_simp [(poissonSwitchBridgeEnergyQuadratureNode_pos N b).ne']

theorem poissonSwitchBridgeEnergyTwoGamma_parameters (N : ℕ) :
    let α := poissonSwitchBridgeEnergyTwoGammaShape N
    let θ := poissonSwitchBridgeEnergyTwoGammaScale N
    let δ := poissonSwitchBridgeEnergyTwoGammaShift N
    δ+α false*θ false+α true*θ true = poissonSwitchBridgeEnergyOmittedMean N ∧
      ∀ j : ℕ, j ≤ 3 → α false*(θ false)^(j+2)+α true*(θ true)^(j+2) =
        (2:ℝ)^(j+1)*S (j+2) N := by
  intro α θ δ
  constructor
  · change δ+poissonSwitchBridgeEnergyTwoGammaShape N false*poissonSwitchBridgeEnergyTwoGammaScale N false+
      poissonSwitchBridgeEnergyTwoGammaShape N true*poissonSwitchBridgeEnergyTwoGammaScale N true = _
    rw [poissonSwitchBridgeEnergyTwoGammaShape_mul_scale,poissonSwitchBridgeEnergyTwoGammaShape_mul_scale]
    unfold δ poissonSwitchBridgeEnergyTwoGammaShift
    ring
  · intro j hj
    unfold α θ
    rw [poissonSwitchBridgeEnergyTwoGammaShape_mul_scale_pow,
      poissonSwitchBridgeEnergyTwoGammaShape_mul_scale_pow,← mul_add]
    exact congrArg (fun x : ℝ ↦ (2:ℝ)^(j+1)*x) (poissonSwitchBridgeEnergyQuadrature_moments N j hj)

def poissonSwitchBridgeEnergyTwoGammaComponent (N : ℕ) (b : Bool) : ProbabilityMeasure ℝ :=
  ⟨gammaMeasure (poissonSwitchBridgeEnergyTwoGammaShape N b) (poissonSwitchBridgeEnergyTwoGammaScale N b)⁻¹,
    isProbabilityMeasure_gammaMeasure (poissonSwitchBridgeEnergyTwoGammaShape_pos N b)
      (inv_pos.mpr (poissonSwitchBridgeEnergyTwoGammaScale_pos N b))⟩

def poissonSwitchBridgeEnergyTwoGammaRemainderLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  ((poissonSwitchBridgeEnergyTwoGammaComponent N false).prod (poissonSwitchBridgeEnergyTwoGammaComponent N true)).map
    (fun p ↦ poissonSwitchBridgeEnergyTwoGammaShift N+p.1+p.2)

def poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N (poissonSwitchBridgeEnergyTwoGammaRemainderLaw N)

theorem ae_poissonSwitchBridgeEnergyTwoGammaRemainderLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyTwoGammaRemainderLaw N : Measure ℝ), 0 ≤ x := by
  let γ (b : Bool) := (poissonSwitchBridgeEnergyTwoGammaComponent N b : Measure ℝ)
  let δ := poissonSwitchBridgeEnergyTwoGammaShift N
  let T (p : ℝ × ℝ) := δ+p.1+p.2
  have hT : Measurable T := (measurable_fst.const_add _).add measurable_snd
  have hg (b : Bool) : ∀ᵐ x ∂γ b, 0 ≤ x := ae_realShapeGamma_nonneg _ _
  change ∀ᵐ x ∂((γ false).prod (γ true)).map T, 0 ≤ x
  refine (ae_map_iff hT.aemeasurable measurableSet_Ici).mpr ?_
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ:=γ false) (ν:=γ true)).ae (hg false)
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ:=γ false) (ν:=γ true)).ae (hg true)
  filter_upwards [h₁,h₂] with p hp₁ hp₂
  exact add_nonneg (add_nonneg (poissonSwitchBridgeEnergyTwoGammaShift_nonneg N) hp₁) hp₂

theorem ae_poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw N : Measure ℝ), 0 ≤ x := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν := (poissonSwitchBridgeEnergyTwoGammaRemainderLaw N : Measure ℝ)
  let c := (4/Real.pi)⁻¹
  let X := poissonSwitchBridgeEnergyPartialSum N
  let F (p : C(unitInterval, ℝ) × ℝ) := c*(X p.1+p.2)
  have hF : Measurable F :=
    (((continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.comp measurable_fst).add measurable_snd).const_mul _
  change ∀ᵐ x ∂(μ.prod ν).map F, 0 ≤ x
  refine (ae_map_iff hF.aemeasurable measurableSet_Ici).mpr ?_
  have hS := (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae
    (ae_poissonSwitchBridgeEnergyTwoGammaRemainderLaw_nonneg N)
  filter_upwards [hS] with p hp
  exact mul_nonneg (by unfold c; positivity)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hp)

def poissonSwitchBridgeEnergyTwoGammaLaplace (u : ℝ) (N : ℕ) : ℝ :=
  let α := poissonSwitchBridgeEnergyTwoGammaShape N
  let θ := poissonSwitchBridgeEnergyTwoGammaScale N
  poissonSwitchBridgeEnergyPartialLaplace u N * Real.exp
    (-u*poissonSwitchBridgeEnergyTwoGammaShift N -
      α false*Real.log (1+u*θ false)-α true*Real.log (1+u*θ true))

theorem integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw
    {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw N : Measure ℝ)) =
      poissonSwitchBridgeEnergyTwoGammaLaplace (u/(4/Real.pi)) N := by
  let v := u/(4/Real.pi)
  let α := poissonSwitchBridgeEnergyTwoGammaShape N
  let θ := poissonSwitchBridgeEnergyTwoGammaScale N
  let δ := poissonSwitchBridgeEnergyTwoGammaShift N
  let γ (b : Bool) := (poissonSwitchBridgeEnergyTwoGammaComponent N b : Measure ℝ)
  let T (p : ℝ × ℝ) := δ+p.1+p.2
  let E (x : ℝ) := Real.exp (-v*x)
  have hv : 0 ≤ v := by unfold v; positivity
  have hT : Measurable T := (measurable_fst.const_add _).add measurable_snd
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  unfold poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw
  rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw]
  change poissonSwitchBridgeEnergyPartialLaplace v N *
    (∫ x, E x ∂((γ false).prod (γ true)).map T) = _
  rw [integral_map hT.aemeasurable hE.aestronglyMeasurable]
  congr 1
  have he (p : ℝ × ℝ) : E (T p) = E δ*(E p.1*E p.2) := by
    unfold E T
    simp only [mul_add,Real.exp_add,mul_assoc]
  have hΓ (b : Bool) : (∫ x, E x ∂γ b) = Real.exp (-α b*Real.log (1+v*θ b)) :=
    integral_exp_neg_mul_realShapeGamma_scale
      (poissonSwitchBridgeEnergyTwoGammaShape_pos N b) (poissonSwitchBridgeEnergyTwoGammaScale_pos N b) hv
  simp_rw [he,integral_const_mul,integral_prod_mul,hΓ]
  change Real.exp (-v*δ)*(Real.exp (-α false*Real.log (1+v*θ false))*
    Real.exp (-α true*Real.log (1+v*θ true))) = _
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end PlanarPoissonSample

end NHBandPoisson
