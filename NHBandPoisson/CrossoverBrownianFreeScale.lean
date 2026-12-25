module

public import NHBandPoisson.CrossoverBrownianDriverCovariance
public import NHBandPoisson.CrossoverCholeskyDiagonalDriver

/-! The free scalar driver at time parameter T is the unit-time
driver multiplied by the square root of T. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem crossoverBrownianBridgePathLaw_scale {T : ℝ} (hT : 0≤T) :
    crossoverBrownianBridgePathLaw T=(crossoverBrownianBridgePathLaw 1).map (fun f ↦ Real.sqrt T • f) := by
  let S (c : ℝ) (f : P) := c • f
  have hS (c : ℝ) : Measurable (S c) := (continuous_id.const_smul c).measurable
  have h : Real.sqrt T*Real.sqrt (2*(1:ℝ)/3)=Real.sqrt (2*T/3) := by
    rw [← Real.sqrt_mul hT]
    congr 1
    ring
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverBrownianBridgePathLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (hS _) (hS _)]
  congr 1
  funext f
  change (Real.sqrt (2*T/3)) • f=Real.sqrt T • (Real.sqrt (2*(1:ℝ)/3) • f)
  rw [smul_smul,h]

theorem crossoverGaussianEndpointLaw_scale {T : ℝ} (hT : 0≤T) :
    crossoverGaussianEndpointLaw T=(crossoverGaussianEndpointLaw 1).map (fun y ↦ Real.sqrt T*y) := by
  apply ProbabilityMeasure.toMeasure_injective
  change gaussianReal 0 T.toNNReal=
    (gaussianReal 0 (1:ℝ).toNNReal).map (fun y : ℝ ↦ Real.sqrt T*y)
  rw [gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.coe_injective
  simp only [NNReal.coe_mk,Real.toNNReal_one,mul_one,
    Real.coe_toNNReal _ hT,Real.sq_sqrt hT]

theorem crossoverBrownianFreeDriverLaw_scale {T : ℝ} (hT : 0≤T) :
    crossoverBrownianFreeDriverLaw T=(crossoverBrownianFreeDriverLaw 1).map (fun f ↦ Real.sqrt T • f) := by
  let c := Real.sqrt T
  let S (f : P) := c • f
  let E (y : ℝ) := c*y
  let G := openBulkPathFromEndpoint
  have hS : Measurable S := (continuous_id.const_smul c).measurable
  have hE : Measurable E := measurable_id.const_mul c
  have hG : Measurable G := continuous_openBulkPathFromEndpoint.measurable
  have hRead : G ∘ Prod.map S E=S ∘ G := by
    funext p
    change c • p.1+(c*p.2) • unitIntervalTime=c • (p.1+p.2 • unitIntervalTime)
    rw [smul_add,smul_smul]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverBrownianFreeDriverLaw,crossoverBrownianBridgePathLaw_scale hT,
    crossoverGaussianEndpointLaw_scale hT,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_prod_map _ _ hS hE,Measure.map_map hG (hS.prodMap hE),Measure.map_map hS hG,hRead]

theorem integral_crossoverBrownianFreeDriver_path {T : ℝ} (hT : 0≤T) :
    (∫ f : P,f ∂(crossoverBrownianFreeDriverLaw T:Measure P))=0 := by
  let μ : Measure P := crossoverBrownianFreeDriverLaw T
  let _ : IsGaussian μ := isGaussian_crossoverBrownianFreeDriverLaw T
  apply ContinuousMap.ext
  intro t
  let e : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ t
  change e (∫ f : P,id f ∂μ)=e 0
  rw [map_zero,← e.integral_comp_comm (IsGaussian.integrable_id (μ:=μ))]
  exact integral_crossoverBrownianFreeDriver_eval hT t

theorem charFunDual_crossoverBrownianFreeDriverLaw {T : ℝ} (hT : 0≤T) (L : StrongDual ℝ P) :
    charFunDual (crossoverBrownianFreeDriverLaw T:Measure P) L=
      Complex.exp (-(T*variance L (crossoverBrownianFreeDriverLaw 1:Measure P):ℝ)/2) := by
  let μ : Measure P := crossoverBrownianFreeDriverLaw 1
  let S : P→L[ℝ]P := Real.sqrt T • ContinuousLinearMap.id ℝ P
  let Q := L.comp S
  let _ : IsGaussian μ := isGaussian_crossoverBrownianFreeDriverLaw 1
  rw [crossoverBrownianFreeDriverLaw_scale hT,ProbabilityMeasure.toMeasure_map]
  change charFunDual (μ.map S) L=_
  rw [charFunDual_map,IsGaussian.charFunDual_eq]
  have hMean : (∫ x : P,Q x ∂μ)=0 := by
    change (∫ x : P,Q (id x) ∂μ)=0
    rw [Q.integral_comp_comm (IsGaussian.integrable_id (μ:=μ)),
      show (∫ x : P,id x ∂μ)=0 from integral_crossoverBrownianFreeDriver_path zero_le_one,map_zero]
  have hVar : variance Q μ=T*variance L μ := by
    have hQ : (Q:P→ℝ)=fun x ↦ Real.sqrt T*L x := by
      funext x
      simp [Q,S,smul_eq_mul]
    rw [hQ,variance_const_mul,Real.sq_sqrt hT]
  change Complex.exp (((∫ x,Q x ∂μ):ℂ)*Complex.I-(variance Q μ:ℂ)/2)=_
  rw [integral_complex_ofReal,hMean,hVar]
  simp only [Complex.ofReal_zero,zero_mul,zero_sub,neg_div]
  rfl

theorem conv_crossoverBrownianFreeDriverLaw {S T : ℝ} (hS : 0≤S) (hT : 0≤T) :
    Measure.conv (crossoverBrownianFreeDriverLaw S:Measure P) (crossoverBrownianFreeDriverLaw T:Measure P)=
      (crossoverBrownianFreeDriverLaw (S+T):Measure P) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_conv,charFunDual_crossoverBrownianFreeDriverLaw hS,
    charFunDual_crossoverBrownianFreeDriverLaw hT,
    charFunDual_crossoverBrownianFreeDriverLaw (add_nonneg hS hT),← Complex.exp_add]
  congr 1
  push_cast
  ring

end NHBandPoisson
