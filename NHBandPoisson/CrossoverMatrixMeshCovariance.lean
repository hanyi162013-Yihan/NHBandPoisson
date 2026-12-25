module

public import NHBandPoisson.CrossoverBrownianMeshCovariance

/-! At a fixed mesh the endpoint covariance of a matrix-weighted
Brownian driver is its integrated matrix Gram. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

set_option maxHeartbeats 7400000 in
theorem covariance_crossoverBrownianMatrixMesh_endpoint {T : ℝ} (hT : 0≤T)
    {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
    (a b : J→unitInterval) (w : J→Matrix A B ℝ) (hab : ∀ j,a j≤b j)
    (hDisjoint : Pairwise (fun i j ↦ b i≤a j∨b j≤a i)) (i k : A) :
    let Q := (ProbabilityMeasure.pi (fun _ : B ↦ crossoverBrownianFreeDriverLaw T)).map
      (crossoverMatrixMeshPath a b w)
    cov[fun f : C(unitInterval,EuclideanSpace ℝ A) ↦ f 1 i,fun f ↦ f 1 k;
      (Q:Measure C(unitInterval,EuclideanSpace ℝ A))] =
        (T • ∑ j,((b j:ℝ)-(a j:ℝ)) • (w j*(w j)ᵀ)) i k := by
  classical
  intro Q
  let μ : Measure P := crossoverBrownianFreeDriverLaw T
  let ν := Measure.pi (fun _ : B ↦ μ)
  let F := crossoverMatrixMeshLinearMap a b w
  let G (h : A) (j : B) (f : P) := crossoverWeightedMeshPath a b (fun c ↦ w c h j) f 1
  let X (h : A) (j : B) (p : B→P) := G h j (p j)
  let E (h : A) : C(unitInterval,EuclideanSpace ℝ A)→L[ℝ]ℝ :=
    (EuclideanSpace.proj h).comp (ContinuousMap.evalCLM ℝ 1)
  have hG (h : A) (j : B) : MemLp (G h j) 2 μ :=
    memLp_crossoverBrownianFreeDriver_mesh_endpoint T a b _
  have hGC (h : A) (j : B) : Continuous (G h j) := by
    have h : Continuous (fun f : P ↦ ((a,b,fun c ↦ w c h j),f)) :=
      continuous_const.prodMk continuous_id
    exact (continuous_eval_const (1:unitInterval)).comp (continuous_crossoverWeightedMeshPath.comp h)
  have hP (j : B) : MeasurePreserving (Function.eval j) ν μ :=
    measurePreserving_eval (fun _ : B ↦ μ) j
  have hX (h : A) (j : B) : MemLp (X h j) 2 ν := (hG h j).comp_measurePreserving (hP j)
  have hMap : (Q:Measure C(unitInterval,EuclideanSpace ℝ A))=ν.map F := rfl
  have hRead (h : A) (p : B→P) : E h (F p)=∑ j,X h j p := rfl
  have hSame (j : B) :
      covariance (X i j) (X k j) ν=T*(∑ c,((b c:ℝ)-(a c:ℝ))*w c i j*w c k j) := by
    have hm : covariance (G i j) (G k j) (ν.map (Function.eval j)) =
        covariance (X i j) (X k j) ν :=
      covariance_map_fun (hGC i j).measurable.aestronglyMeasurable
        (hGC k j).measurable.aestronglyMeasurable (hP j).measurable.aemeasurable
    rw [(hP j).map_eq] at hm
    exact hm.symm.trans (covariance_crossoverBrownianFreeDriver_mesh_endpoint hT a b _ _ hab hDisjoint)
  have hOff (j l : B) (hjl : j≠l) : covariance (X i j) (X k l) ν=0 := by
    have hπ : iIndepFun (fun j (p : B→P) ↦ p j) ν :=
      iIndepFun_pi (X:=fun _ : B ↦ (id:P→P)) (fun _ ↦ aemeasurable_id)
    have hI := (hπ.indepFun hjl).comp (hGC i j).measurable (hGC k l).measurable
    exact hI.covariance_eq_zero (hX i j) (hX k l)
  change covariance (E i) (E k) _=_
  rw [hMap,covariance_map_fun (E i).continuous.measurable.aestronglyMeasurable
    (E k).continuous.measurable.aestronglyMeasurable F.continuous.measurable.aemeasurable]
  change covariance (fun p ↦ E i (F p)) (fun p ↦ E k (F p)) ν=_
  rw [funext (hRead i),funext (hRead k),covariance_fun_sum_fun_sum (hX i) (hX k)]
  calc
    _ = ∑ j : B,T*(∑ c,((b c:ℝ)-(a c:ℝ))*w c i j*w c k j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · exact hSame j
      · exact fun l _ hlj ↦ hOff j l hlj.symm
      · simp
    _ = _ := by
      simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem integral_crossoverBrownianMatrixMesh_endpoint {T : ℝ} (hT : 0≤T)
    {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
    (a b : J→unitInterval) (w : J→Matrix A B ℝ) (i : A) :
    let Q := (ProbabilityMeasure.pi (fun _ : B ↦ crossoverBrownianFreeDriverLaw T)).map
      (crossoverMatrixMeshPath a b w)
    (∫ f : C(unitInterval,EuclideanSpace ℝ A),f 1 i
      ∂(Q:Measure C(unitInterval,EuclideanSpace ℝ A)))=0 := by
  intro Q
  let μ : Measure P := crossoverBrownianFreeDriverLaw T
  let ν := Measure.pi (fun _ : B ↦ μ)
  let F := crossoverMatrixMeshLinearMap a b w
  let G (j : B) (f : P) := crossoverWeightedMeshPath a b (fun c ↦ w c i j) f 1
  let X (j : B) (p : B→P) := G j (p j)
  let E : C(unitInterval,EuclideanSpace ℝ A)→L[ℝ]ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousMap.evalCLM ℝ 1)
  have hMap : (Q:Measure C(unitInterval,EuclideanSpace ℝ A))=ν.map F := rfl
  have hG (j : B) : MemLp (G j) 2 μ :=
    memLp_crossoverBrownianFreeDriver_mesh_endpoint T a b _
  have hP (j : B) : MeasurePreserving (Function.eval j) ν μ :=
    measurePreserving_eval (fun _ : B ↦ μ) j
  have hX (j : B) : Integrable (X j) ν :=
    ((hG j).comp_measurePreserving (hP j)).integrable (by norm_num)
  have hZero (j : B) : (∫ f,G j f ∂μ)=0 := by
    simp_rw [G,crossoverWeightedMeshPath_apply,smul_eq_mul]
    have hI (c : J) : Integrable (fun f : P ↦ w c i j*(f (min 1 (b c))-f (min 1 (a c)))) μ :=
      (((memLp_crossoverBrownianFreeDriver_eval T (min 1 (b c))).sub
        (memLp_crossoverBrownianFreeDriver_eval T (min 1 (a c)))).const_mul _).integrable (by norm_num)
    rw [integral_finsetSum _ (fun c _ ↦ hI c)]
    apply Finset.sum_eq_zero
    intro c _
    rw [integral_const_mul,integral_sub
      ((memLp_crossoverBrownianFreeDriver_eval T (min 1 (b c))).integrable (by norm_num))
      ((memLp_crossoverBrownianFreeDriver_eval T (min 1 (a c))).integrable (by norm_num)),
      integral_crossoverBrownianFreeDriver_eval hT,integral_crossoverBrownianFreeDriver_eval hT,
      sub_self,mul_zero]
  change (∫ f,E f ∂(Q:Measure C(unitInterval,EuclideanSpace ℝ A)))=0
  rw [hMap,integral_map F.continuous.measurable.aemeasurable E.continuous.aestronglyMeasurable]
  change (∫ p,∑ j,X j p ∂ν)=0
  rw [integral_finsetSum _ (fun j _ ↦ hX j)]
  apply Finset.sum_eq_zero
  intro j _
  have hGt : AEStronglyMeasurable (G j) (ν.map (Function.eval j)) := by
    rw [(hP j).map_eq]
    exact (hG j).aestronglyMeasurable
  have h := integral_map (hP j).measurable.aemeasurable hGt
  rw [(hP j).map_eq] at h
  exact h.symm.trans (hZero j)

theorem crossoverMatrixRowEndpointCrossMoment_brownianMesh {T : ℝ} (hT : 0≤T)
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (a b : J→unitInterval) (w : J→Matrix I I ℝ) (hab : ∀ j,a j≤b j)
    (hDisjoint : Pairwise (fun i j ↦ b i≤a j∨b j≤a i)) :
    let Q := (ProbabilityMeasure.pi (fun _ : I ↦ crossoverBrownianFreeDriverLaw T)).map
      (crossoverMatrixMeshPath a b w)
    crossoverMatrixRowEndpointCrossMoment Q 1=T • ∑ j,((b j:ℝ)-(a j:ℝ)) • (w j*(w j)ᵀ) := by
  intro Q
  let V := C(unitInterval,EuclideanSpace ℝ I)
  let _ : IsGaussian (Q:Measure V) := isGaussian_crossoverBrownianMatrixMeshLaw T a b w
  have hLp : MemLp (fun f : V ↦ f) 2 (Q:Measure V) := IsGaussian.memLp_two_id
  have h₂ := hLp.integrable_norm_pow (by decide : (2:ℕ)≠0)
  let E (i : I) : V→L[ℝ]ℝ := (EuclideanSpace.proj i).comp (ContinuousMap.evalCLM ℝ 1)
  ext i k
  rw [crossoverMatrixRowEndpointCrossMoment_apply Q h₂ i k 1]
  have hc := covariance_crossoverBrownianMatrixMesh_endpoint hT a b w hab hDisjoint i k
  change covariance (E i) (E k) (Q:Measure V)=_ at hc
  rw [covariance_eq_sub (hLp.continuousLinearMap_comp (E i)) (hLp.continuousLinearMap_comp (E k)),
    show (∫ f : V,E i f ∂(Q:Measure V))=0 from integral_crossoverBrownianMatrixMesh_endpoint hT a b w i,
    show (∫ f : V,E k f ∂(Q:Measure V))=0 from integral_crossoverBrownianMatrixMesh_endpoint hT a b w k,
    mul_zero,sub_zero] at hc
  exact hc

end NHBandPoisson
