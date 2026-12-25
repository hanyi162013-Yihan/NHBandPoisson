module

public import NHBandPoisson.CrossoverGaussianWeightedMeshLimit
public import NHBandPoisson.CrossoverContinuumOverlapKernel

/-! Frozen diagonal-weighted Brownian shear drivers have positive
terminal variance. The independent free endpoint gives a lower bound
that needs only the weighted lengths of the mesh intervals. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
variable {J : Type*} [Fintype J]

def crossoverBrownianMeshLaw (t : ℝ) (a b : J→unitInterval) (w : J→ℝ) : ProbabilityMeasure P :=
  (((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map
    openBulkPathFromEndpoint).map (crossoverWeightedMeshPath a b w)

private def meshLinearMap (a b : J→unitInterval) (w : J→ℝ) : P→L[ℝ]P :=
  ∑ j,w j • (ContinuousMap.compCLM ℝ ℝ
    ⟨fun t ↦ min t (b j),continuous_id.min continuous_const⟩ -
    ContinuousMap.compCLM ℝ ℝ ⟨fun t ↦ min t (a j),continuous_id.min continuous_const⟩)

private theorem meshLinearMap_apply (a b : J→unitInterval) (w : J→ℝ) (f : P) :
    meshLinearMap a b w f=crossoverWeightedMeshPath a b w f := by
  simp only [meshLinearMap,crossoverWeightedMeshPath,sum_apply,
    smul_apply,sub_apply,ContinuousMap.compCLM_apply]

private def freePathLinearMap : P×ℝ→L[ℝ]P :=
  ContinuousLinearMap.fst ℝ P ℝ+(ContinuousLinearMap.snd ℝ P ℝ).smulRight unitIntervalTime

theorem isGaussian_crossoverBrownianMeshLaw (t : ℝ) (a b : J→unitInterval) (w : J→ℝ) :
    IsGaussian (crossoverBrownianMeshLaw t a b w:Measure P) := by
  let μ : Measure P := crossoverBrownianBridgePathLaw t
  let ν := gaussianReal 0 t.toNNReal
  let _ : IsGaussian μ := isGaussian_crossoverBrownianBridgePathLaw t
  let _ : IsGaussian ν := by unfold ν; infer_instance
  let T := freePathLinearMap
  let S := meshLinearMap a b w
  have hS : (S:P→P)=crossoverWeightedMeshPath a b w := funext (meshLinearMap_apply a b w)
  unfold crossoverBrownianMeshLaw
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,← hS]
  change IsGaussian (((μ.prod ν).map T).map S)
  infer_instance

theorem integrable_norm_sq_crossoverBrownianMeshLaw (t : ℝ) (a b : J→unitInterval) (w : J→ℝ) :
    Integrable (fun f : P ↦ ‖f‖^2) (crossoverBrownianMeshLaw t a b w:Measure P) := by
  let _ := isGaussian_crossoverBrownianMeshLaw t a b w
  exact (IsGaussian.memLp_two_id (μ:=(crossoverBrownianMeshLaw t a b w:Measure P))).integrable_norm_pow
    (by decide : (2:ℕ)≠0)

set_option maxHeartbeats 5700000 in
theorem crossoverBrownianMeshLaw_endpointVariance_ge {t : ℝ} (ht : 0≤t)
    (a b : J→unitInterval) (w : J→ℝ) :
    t*(∑ j,w j*((b j:ℝ)-(a j:ℝ)))^2 ≤
      variance (fun f : P ↦ f 1) (crossoverBrownianMeshLaw t a b w:Measure P) := by
  let μ : Measure P := crossoverBrownianBridgePathLaw t
  let ν := gaussianReal 0 t.toNNReal
  let _ : IsGaussian μ := isGaussian_crossoverBrownianBridgePathLaw t
  let _ : IsGaussian ν := by unfold ν; infer_instance
  let Q := crossoverBrownianMeshLaw t a b w
  let S := meshLinearMap a b w
  let T := freePathLinearMap
  let E : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ 1
  let A := E.comp S
  let h : ℝ := ∑ j,w j*((b j:ℝ)-(a j:ℝ))
  have hS : (S:P→P)=crossoverWeightedMeshPath a b w := funext (meshLinearMap_apply a b w)
  have hMap : (Q:Measure P)=(μ.prod ν).map (S.comp T) := by
    unfold Q crossoverBrownianMeshLaw
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,← hS]
    change ((μ.prod ν).map T).map S=(μ.prod ν).map (S.comp T)
    exact Measure.map_map S.continuous.measurable T.continuous.measurable
  have hTime : A unitIntervalTime=h := by
    change S unitIntervalTime 1=_
    rw [meshLinearMap_apply,crossoverWeightedMeshPath_apply]
    simp [unitIntervalTime,h,min_eq_right (a _).2.2,min_eq_right (b _).2.2]
  have hSplits (p : P×ℝ) : E ((S.comp T) p)=A p.1+h*p.2 := by
    change A (p.1+p.2 • unitIntervalTime)=_
    rw [map_add,map_smul,hTime,smul_eq_mul,mul_comm p.2]
  have hA : MemLp (A:P→ℝ) 2 μ := (IsGaussian.memLp_two_id (μ:=μ)).continuousLinearMap_comp A
  have hV : MemLp (fun x : ℝ ↦ h*x) 2 ν :=
    (IsGaussian.memLp_two_id (μ:=ν)).const_mul h
  have hGaussian : Var[fun x : ℝ ↦ h*x;ν]=h^2*t := by
    change Var[fun x : ℝ ↦ h*id x;gaussianReal 0 t.toNNReal]=_
    rw [variance_const_mul,variance_id_gaussianReal,Real.coe_toNNReal _ ht]
  have hVar : h^2*t≤Var[(E:P→ℝ);(Q:Measure P)] := by
    rw [hMap,variance_map E.continuous.measurable.aemeasurable
      (S.comp T).continuous.measurable.aemeasurable]
    change h^2*t≤Var[fun p ↦ E ((S.comp T) p);μ.prod ν]
    simp_rw [hSplits]
    rw [variance_add_prod hA hV,hGaussian]
    exact le_add_of_nonneg_left (variance_nonneg A μ)
  change t*h^2≤Var[(E:P→ℝ);(Q:Measure P)]
  rwa [mul_comm t]

theorem crossoverBrownianMeshLaw_endpointCrossMoment_ge {t : ℝ} (ht : 0≤t)
    (a b : J→unitInterval) (w : J→ℝ) :
    t*(∑ j,w j*((b j:ℝ)-(a j:ℝ)))^2 ≤
      crossoverPathEndpointCrossMoment (crossoverBrownianMeshLaw t a b w) 1 := by
  let Q := crossoverBrownianMeshLaw t a b w
  let E : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ 1
  have hVar : t*(∑ j,w j*((b j:ℝ)-(a j:ℝ)))^2≤Var[(E:P→ℝ);(Q:Measure P)] :=
    crossoverBrownianMeshLaw_endpointVariance_ge ht a b w
  let _ := isGaussian_crossoverBrownianMeshLaw t a b w
  have hE : MemLp (E:P→ℝ) 2 (Q:Measure P) := (IsGaussian.memLp_two_id (μ:=(Q:Measure P))).continuousLinearMap_comp E
  rw [crossoverPathEndpointCrossMoment_apply Q (integrable_norm_sq_crossoverBrownianMeshLaw t a b w)]
  have hVar' := variance_eq_sub hE
  change Var[(E:P→ℝ);(Q:Measure P)] =
    (∫ f : P,(f 1)^2 ∂(Q:Measure P))-(∫ f : P,f 1 ∂(Q:Measure P))^2 at hVar'
  rw [hVar'] at hVar
  simpa only [pow_two] using hVar.trans (sub_le_self _ (sq_nonneg _))

theorem crossoverBrownianMeshLaw_endpointCrossMoment_pos {t : ℝ} (ht : 0<t)
    (a b : J→unitInterval) (w : J→ℝ)
    (hWeights : ∀ j,0≤w j) (hab : ∀ j,a j≤b j) (hSome : ∃ j,0<w j ∧ a j<b j) :
    0<crossoverPathEndpointCrossMoment (crossoverBrownianMeshLaw t a b w) 1 := by
  have hSum : 0<∑ j,w j*((b j:ℝ)-(a j:ℝ)) := by
    obtain ⟨j,hw,htime⟩ := hSome
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hWeights i) (sub_nonneg.mpr (hab i)))
      ⟨j,Finset.mem_univ j,mul_pos hw (sub_pos.mpr htime)⟩
  exact (mul_pos ht (sq_pos_of_pos hSum)).trans_le
    (crossoverBrownianMeshLaw_endpointCrossMoment_ge ht.le a b w)

end NHBandPoisson
