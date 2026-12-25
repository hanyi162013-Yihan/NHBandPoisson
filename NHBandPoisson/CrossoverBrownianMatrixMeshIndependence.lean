module

public import NHBandPoisson.CrossoverBrownianMatrixMeshInterval
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Matrix-weighted Brownian meshes have independent increments on
disjoint time intervals, including intervals cutting grid cells. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
local notation "D" => C(unitInterval,ℝ)
local notation "E" => EuclideanSpace ℝ A
local notation "V" => C(unitInterval,E)

private theorem crossoverUnitIntervalClip_mem_interval {s t : unitInterval} (hst : s≤t)
    (x : unitInterval) : s≤crossoverUnitIntervalClip s t x ∧ crossoverUnitIntervalClip s t x≤t :=
  ⟨le_max_left _ _,max_le hst (min_le_left _ _)⟩

set_option maxHeartbeats 8500000 in
omit [Fintype A] in
private theorem covariance_crossoverBrownianMatrixMesh_disjoint_products {T : ℝ} (hT : 0≤T)
    (a b : J→unitInterval) (w₁ w₂ : J→Matrix A B ℝ) (hab : ∀ j,a j≤b j)
    {s t u v : unitInterval} (hst : s≤t) (huv : u≤v) (htu : t≤u) (i l : A) :
    let c := crossoverUnitIntervalClip s t
    let d := crossoverUnitIntervalClip u v
    let ν := Measure.pi (fun _ : B ↦ (crossoverBrownianFreeDriverLaw T:Measure D))
    cov[fun f : B→D ↦ crossoverMatrixMeshPath (c ∘ a) (c ∘ b) w₁ f 1 i,
      fun f : B→D ↦ crossoverMatrixMeshPath (d ∘ a) (d ∘ b) w₂ f 1 l;ν]=0 := by
  intro c d ν
  let μ : Measure D := crossoverBrownianFreeDriverLaw T
  let H (p : unitInterval→unitInterval) (w : J→Matrix A B ℝ)
      (i : A) (k : B) (j : J) (f : D) := w j i k*(f (p (b j))-f (p (a j)))
  let X (p : unitInterval→unitInterval) (w : J→Matrix A B ℝ)
      (i : A) (k : B) (f : B→D) := ∑ j,H p w i k j (f k)
  have hRead (p : unitInterval→unitInterval) (w : J→Matrix A B ℝ) (i : A) (f : B→D) :
      crossoverMatrixMeshPath (p ∘ a) (p ∘ b) w f 1 i=∑ k,X p w i k f := by
    simp only [crossoverMatrixMeshPath,ContinuousMap.coe_mk,PiLp.toLp_apply,
      crossoverWeightedMeshPath_apply,Function.comp_apply,smul_eq_mul,X,H]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    rw [min_eq_right (show p (b j)≤1 from (p (b j)).2.2),
      min_eq_right (show p (a j)≤1 from (p (a j)).2.2)]
  have hLp (p : unitInterval→unitInterval) (w : J→Matrix A B ℝ) (i : A) (k : B) (j : J) :
      MemLp (H p w i k j) 2 μ :=
    ((memLp_crossoverBrownianFreeDriver_eval T _).sub
      (memLp_crossoverBrownianFreeDriver_eval T _)).const_mul _
  have hCont (p : unitInterval→unitInterval) (w : J→Matrix A B ℝ) (i : A) (k : B) :
      Continuous (fun f : D ↦ ∑ j,H p w i k j f) := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul ((continuous_eval_const (p (b j))).sub (continuous_eval_const (p (a j))))
  have hEval (k : B) : MeasurePreserving (Function.eval k) ν μ :=
    measurePreserving_eval (fun _ : B ↦ μ) k
  have hX (p : unitInterval→unitInterval) (w : J→Matrix A B ℝ) (i : A) (k : B) :
      MemLp (X p w i k) 2 ν :=
    (memLp_finsetSum _ (fun j _ ↦ hLp p w i k j)).comp_measurePreserving (hEval k)
  have hSame (k : B) :
      covariance (X c w₁ i k) (X d w₂ l k) ν=0 := by
    let U (f : D) := ∑ j,H c w₁ i k j f
    let W (f : D) := ∑ j,H d w₂ l k j f
    have h := covariance_map_fun (μ:=ν) (hCont c w₁ i k).measurable.aestronglyMeasurable
      (hCont d w₂ l k).measurable.aestronglyMeasurable (hEval k).measurable.aemeasurable
    rw [(hEval k).map_eq] at h
    change covariance U W μ=covariance (X c w₁ i k) (X d w₂ l k) ν at h
    rw [← h]
    unfold U W
    rw [covariance_fun_sum_fun_sum (hLp c w₁ i k) (hLp d w₂ l k)]
    have hz (j r : J) : covariance (H c w₁ i k j) (H d w₂ l k r) μ=0 := by
      have hcd : c (b j)≤d (a r) :=
        (crossoverUnitIntervalClip_mem_interval hst _).2.trans (htu.trans
          (crossoverUnitIntervalClip_mem_interval huv _).1)
      unfold H
      rw [covariance_const_mul_left,covariance_const_mul_right,
        covariance_crossoverBrownianFreeDriver_disjoint_increments hT
          (monotone_crossoverUnitIntervalClip s t (hab j))
          (monotone_crossoverUnitIntervalClip u v (hab r)) (Or.inl hcd),mul_zero,mul_zero]
    simp only [hz,Finset.sum_const_zero]
  have hOff (k q : B) (hkq : k≠q) : covariance (X c w₁ i k) (X d w₂ l q) ν=0 := by
    have hπ : iIndepFun (fun k (p : B→D) ↦ p k) ν :=
      iIndepFun_pi (X:=fun _ : B ↦ (id:D→D)) (fun _ ↦ aemeasurable_id)
    have hI := (hπ.indepFun hkq).comp (hCont c w₁ i k).measurable (hCont d w₂ l q).measurable
    exact hI.covariance_eq_zero (hX c w₁ i k) (hX d w₂ l q)
  simp_rw [hRead]
  rw [covariance_fun_sum_fun_sum (hX c w₁ i) (hX d w₂ l)]
  have hz (k q : B) : covariance (X c w₁ i k) (X d w₂ l q) ν=0 := by
    rcases eq_or_ne k q with h | h
    · subst q
      exact hSame k
    · exact hOff k q h
  simp only [hz,Finset.sum_const_zero]

set_option maxHeartbeats 11000000 in
theorem indepFun_crossoverBrownianMatrixMesh_disjoint_increments {T : ℝ} (hT : 0≤T)
    (a b : J→unitInterval) (w : J→Matrix A B ℝ) (hab : ∀ j,a j≤b j)
    {s t u v : unitInterval} (hst : s≤t) (huv : u≤v) (htu : t≤u) :
    let Q := (ProbabilityMeasure.pi (fun _ : B ↦ crossoverBrownianFreeDriverLaw T)).map
      (crossoverMatrixMeshPath a b w)
    IndepFun (fun f : V ↦ f t-f s) (fun f : V ↦ f v-f u) (Q:Measure V) := by
  classical
  intro Q
  let μ : Measure V := Q
  let ν := Measure.pi (fun _ : B ↦ (crossoverBrownianFreeDriverLaw T:Measure D))
  let U := crossoverMatrixMeshLinearMap a b w
  let e (r : unitInterval) := ContinuousMap.evalCLM (R:=ℝ) (M:=E) r
  let F := e t-e s
  let G := e v-e u
  have hLaw : μ=ν.map U := rfl
  let _ : IsGaussian μ := isGaussian_crossoverBrownianMatrixMeshLaw T a b w
  have hG : HasGaussianLaw (fun f : V ↦ (F f,G f)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun (F.prod G)
  change IndepFun F G μ
  apply hG.indepFun_of_covariance_strongDual
  intro L₁ L₂
  let c (H : V→L[ℝ]E) (i : A) := (EuclideanSpace.proj i).comp H
  have hLp (H : V→L[ℝ]E) (i : A) : MemLp (c H i) 2 μ :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp (c H i)
  have hCross (i j : A) : covariance (c F i) (c G j) μ=0 := by
    rw [hLaw,covariance_map_fun (c F i).continuous.measurable.aestronglyMeasurable
      (c G j).continuous.measurable.aestronglyMeasurable U.continuous.measurable.aemeasurable]
    change cov[fun f : B→D ↦ (c F i) (U f),fun f : B→D ↦ (c G j) (U f);ν]=0
    have hF' (f : B→D) : (c F i) (U f)=crossoverMatrixMeshPath
        (crossoverUnitIntervalClip s t ∘ a) (crossoverUnitIntervalClip s t ∘ b) w f 1 i :=
      congrArg (fun x : E ↦ x i) (crossoverMatrixMeshPath_increment_eq_clipped_endpoint a b w f hst)
    have hG' (f : B→D) : (c G j) (U f)=crossoverMatrixMeshPath
        (crossoverUnitIntervalClip u v ∘ a) (crossoverUnitIntervalClip u v ∘ b) w f 1 j :=
      congrArg (fun x : E ↦ x j) (crossoverMatrixMeshPath_increment_eq_clipped_endpoint a b w f huv)
    simp_rw [hF',hG']
    exact covariance_crossoverBrownianMatrixMesh_disjoint_products hT a b w w hab hst huv htu i j
  let d := EuclideanSpace.basisFun A ℝ
  have hExpand (L : StrongDual ℝ E) (H : V→L[ℝ]E) :
      (L ∘ H)=(fun f : V ↦ ∑ j,L (d j)*c H j f) := by
    funext f
    have h := congrArg L (d.sum_repr (H f))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    rw [Function.comp_apply,← h]
    apply Finset.sum_congr rfl
    intro j _
    change (c H j f)*L (d j)=L (d j)*(c H j f)
    exact mul_comm _ _
  rw [hExpand L₁ F,hExpand L₂ G,
    covariance_fun_sum_fun_sum (fun i ↦ (hLp F i).const_mul _) (fun j ↦ (hLp G j).const_mul _)]
  have hz (i j : A) : cov[fun f ↦ L₁ (d i)*(c F i) f,fun f ↦ L₂ (d j)*(c G j) f;μ]=0 := by
    rw [covariance_const_mul_left,covariance_const_mul_right,hCross,mul_zero,mul_zero]
  simp only [hz,Finset.sum_const_zero]

end NHBandPoisson
