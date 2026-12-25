module

public import NHBandPoisson.CrossoverMatrixMeshCovariance
public import NHBandPoisson.GaussianLawFromCoordinateMoments
public import NHBandPoisson.WeightedSphericalPowerMomentLimit

/-! A matrix-weighted Brownian mesh has centered Gaussian increments.
The covariance over any interval is the Gram sum over the mesh
pieces intersecting that interval. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
local notation "E" => EuclideanSpace ℝ A
local notation "V" => C(unitInterval,E)

set_option maxHeartbeats 6100000 in
theorem map_crossoverBrownianMatrixMesh_endpoint (T : ℝ) (hT : 0≤T)
    [DecidableEq A] (a b : J→unitInterval) (w : J→Matrix A B ℝ) (hab : ∀ j,a j≤b j)
    (hDisjoint : Pairwise (fun i j ↦ b i≤a j∨b j≤a i)) :
    let Q := (ProbabilityMeasure.pi (fun _ : B ↦ crossoverBrownianFreeDriverLaw T)).map
      (crossoverMatrixMeshPath a b w)
    Q.map (fun f : V ↦ f 1)=zeroMeanMultivariateGaussianLaw
      (T • ∑ j,((b j:ℝ)-(a j:ℝ)) • (w j*(w j)ᵀ)) := by
  intro Q
  let S := T • ∑ j,((b j:ℝ)-(a j:ℝ)) • (w j*(w j)ᵀ)
  let e := ContinuousMap.evalCLM (R:=ℝ) (M:=E) (1:unitInterval)
  let μ := (Q:Measure V).map e
  let _ : IsGaussian (Q:Measure V) := isGaussian_crossoverBrownianMatrixMeshLaw T a b w
  let _ : IsGaussian μ := by unfold μ; infer_instance
  have hMean (i : A) : (∫ x : E,x i ∂μ)=0 := by
    rw [show μ=(Q:Measure V).map e from rfl,integral_map e.continuous.measurable.aemeasurable
      (PiLp.continuous_apply 2 _ i).measurable.aestronglyMeasurable]
    exact integral_crossoverBrownianMatrixMesh_endpoint hT a b w i
  have hCov (i j : A) : cov[fun x : E ↦ x i,fun x : E ↦ x j;μ]=S i j := by
    rw [show μ=(Q:Measure V).map e from rfl,
      covariance_map_fun (PiLp.continuous_apply 2 _ i).measurable.aestronglyMeasurable
        (PiLp.continuous_apply 2 _ j).measurable.aestronglyMeasurable e.continuous.measurable.aemeasurable]
    exact covariance_crossoverBrownianMatrixMesh_endpoint hT a b w hab hDisjoint i j
  apply ProbabilityMeasure.toMeasure_injective
  exact gaussianLaw_eq_multivariateGaussian_of_coordinates μ S hMean hCov

def crossoverUnitIntervalClip (s t u : unitInterval) : unitInterval :=
  max s (min t u)

theorem monotone_crossoverUnitIntervalClip (s t : unitInterval) :
    Monotone (crossoverUnitIntervalClip s t) :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl h)

private theorem sub_eval_min_eq_sub_eval_clip {F : Type*} [AddCommGroup F]
    (f : unitInterval→F) {s t : unitInterval} (hst : s≤t) (u : unitInterval) :
    f (min t u)-f (min s u)=f (crossoverUnitIntervalClip s t u)-f s := by
  rcases le_total u s with hu | hu
  · unfold crossoverUnitIntervalClip
    rw [min_eq_right (hu.trans hst),min_eq_right hu,max_eq_left hu,sub_self,sub_self]
  · rw [min_eq_left hu,crossoverUnitIntervalClip,max_eq_right (le_min hst hu)]

omit [Fintype A] in
theorem crossoverMatrixMeshPath_increment_eq_clipped_endpoint
    (a b : J→unitInterval) (w : J→Matrix A B ℝ) (f : B→C(unitInterval,ℝ))
    {s t : unitInterval} (hst : s≤t) :
    crossoverMatrixMeshPath a b w f t-crossoverMatrixMeshPath a b w f s =
      crossoverMatrixMeshPath (crossoverUnitIntervalClip s t ∘ a)
        (crossoverUnitIntervalClip s t ∘ b) w f 1 := by
  ext i
  simp only [crossoverMatrixMeshPath,ContinuousMap.coe_mk,PiLp.toLp_apply,PiLp.sub_apply,
    ← Finset.sum_sub_distrib,crossoverWeightedMeshPath_apply,smul_eq_mul,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro j _
  rw [min_eq_right (show crossoverUnitIntervalClip s t (b j)≤1 from (crossoverUnitIntervalClip s t (b j)).2.2),
    min_eq_right (show crossoverUnitIntervalClip s t (a j)≤1 from (crossoverUnitIntervalClip s t (a j)).2.2)]
  rw [← mul_sub,sub_sub_sub_comm,
    sub_eval_min_eq_sub_eval_clip (f d) hst,sub_eval_min_eq_sub_eval_clip (f d) hst,sub_sub_sub_cancel_right]

set_option maxHeartbeats 7800000 in
theorem map_crossoverBrownianMatrixMesh_increment (T : ℝ) (hT : 0≤T)
    [DecidableEq A] (a b : J→unitInterval) (w : J→Matrix A B ℝ) (hab : ∀ j,a j≤b j)
    (hDisjoint : Pairwise (fun i j ↦ b i≤a j∨b j≤a i)) {s t : unitInterval} (hst : s≤t) :
    let Q := (ProbabilityMeasure.pi (fun _ : B ↦ crossoverBrownianFreeDriverLaw T)).map
      (crossoverMatrixMeshPath a b w)
    let c := crossoverUnitIntervalClip s t
    Q.map (fun f : V ↦ f t-f s)=zeroMeanMultivariateGaussianLaw
      (T • ∑ j,((c (b j):ℝ)-(c (a j):ℝ)) • (w j*(w j)ᵀ)) := by
  intro Q c
  let ν := ProbabilityMeasure.pi (fun _ : B ↦ crossoverBrownianFreeDriverLaw T)
  let U := crossoverMatrixMeshLinearMap a b w
  let U' := crossoverMatrixMeshLinearMap (c ∘ a) (c ∘ b) w
  let F (f : V) := f t-f s
  let G (f : V) := f 1
  have hF : Continuous F := (continuous_eval_const t).sub (continuous_eval_const s)
  have hG : Continuous G := continuous_eval_const (1:unitInterval)
  have hEq : F ∘ U=G ∘ U' := funext (fun f ↦ crossoverMatrixMeshPath_increment_eq_clipped_endpoint a b w f hst)
  have hMap : Q.map F=(ν.map U').map G := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    change ((ν:Measure (B→C(unitInterval,ℝ))).map U).map F=
      ((ν:Measure (B→C(unitInterval,ℝ))).map U').map G
    rw [Measure.map_map hF.measurable U.continuous.measurable,
      Measure.map_map hG.measurable U'.continuous.measurable,hEq]
  rw [hMap]
  have hc := monotone_crossoverUnitIntervalClip s t
  exact map_crossoverBrownianMatrixMesh_endpoint T hT (c ∘ a) (c ∘ b) w
    (fun j ↦ hc (hab j)) (by
      intro i j hij
      exact (hDisjoint hij).imp (fun h ↦ hc h) (fun h ↦ hc h))

end NHBandPoisson
