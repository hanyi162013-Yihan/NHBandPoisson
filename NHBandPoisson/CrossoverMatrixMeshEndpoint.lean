module

public import NHBandPoisson.CrossoverMatrixShearMeshClosure

/-! A nonsingular average matrix weight gives a positive definite
terminal covariance for the limiting matrix-weighted Brownian path. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "P" => C(unitInterval,ℝ)
local notation "E" => EuclideanSpace ℝ I
local notation "V" => C(unitInterval,E)
local notation "R" => Matrix I I ℝ

set_option maxHeartbeats 5500000 in
omit [DecidableEq I] in
private theorem crossoverMatrixMeshPath_endpoint_dotProduct (a b : J→unitInterval) (w : J→R)
    (x : I→ℝ) (f : I→P) :
    x ⬝ᵥ (crossoverMatrixMeshPath a b w f 1).ofLp =
      ∑ i : I,crossoverWeightedMeshPath a b (fun j ↦ ∑ v : I,x v*w j v i) (f i) 1 := by
  simp only [dotProduct,crossoverMatrixMeshPath,crossoverWeightedMeshPath_apply,
    ContinuousMap.coe_mk,WithLp.ofLp_toLp,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

set_option maxHeartbeats 13800000 in
theorem crossoverBrownianMatrixMesh_endpoint_quadratic_lower {t : ℝ} (ht : 0≤t)
    (a b : J→unitInterval) (w : J→R) :
    let Q := (ProbabilityMeasure.pi (fun _ : I ↦ crossoverBrownianFreeDriverLaw t)).map
      (crossoverMatrixMeshPath a b w)
    let C := crossoverMatrixRowEndpointCrossMoment Q 1
    let B := ∑ j,((b j:ℝ)-(a j:ℝ)) • w j
    C.IsHermitian ∧ ∀ x : I→ℝ,(∑ i : I,t*((Bᵀ *ᵥ x) i)^2)≤x ⬝ᵥ (C *ᵥ x) := by
  intro Q C B
  let ρ := crossoverBrownianFreeDriverLaw t
  let μ := Measure.pi (fun _ : I ↦ (ρ:Measure P))
  let T := crossoverMatrixMeshLinearMap a b w
  have hLaw : (Q:Measure V)=μ.map T := rfl
  let _ : IsGaussian (Q:Measure V) := isGaussian_crossoverBrownianMatrixMeshLaw t a b w
  have hall : MemLp (fun f : V ↦ f) 2 (Q:Measure V) := IsGaussian.memLp_two_id
  have h₂ : Integrable (fun f : V ↦ ‖f‖^2) (Q:Measure V) :=
    hall.integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hEntry (i j : I) : C i j=∫ f : V,f 1 i*f 1 j ∂(Q:Measure V) :=
    crossoverMatrixRowEndpointCrossMoment_apply Q h₂ i j 1
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial,hEntry,hEntry]
    simp only [mul_comm]
  intro x
  let Λ : V→L[ℝ]ℝ := (innerSL ℝ (WithLp.toLp 2 x)).comp (ContinuousMap.evalCLM ℝ 1)
  have hΛ (f : V) : Λ f=x ⬝ᵥ (f 1).ofLp := by
    change ⟪WithLp.toLp 2 x,f 1⟫_ℝ=_
    simp only [PiLp.inner_apply,RCLike.inner_apply,RCLike.conj_to_real,dotProduct,mul_comm]
  have hp (i j : I) : Integrable (fun f : V ↦ f 1 i*f 1 j) (Q:Measure V) := by
    let U (a : I) : V→L[ℝ]ℝ := (EuclideanSpace.proj a).comp (ContinuousMap.evalCLM ℝ 1)
    exact (hall.continuousLinearMap_comp (U i)).integrable_mul (hall.continuousLinearMap_comp (U j))
  have hQuad : x ⬝ᵥ (C *ᵥ x)=∫ f : V,(Λ f)^2 ∂(Q:Measure V) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,hEntry]
    have hI (i : I) : Integrable (fun f : V ↦ ∑ j, x i*((f 1 i*f 1 j)*x j)) (Q:Measure V) :=
      integrable_finsetSum _ fun j _ ↦ ((hp i j).mul_const _).const_mul _
    simp_rw [← integral_mul_const,← integral_const_mul]
    simp_rw [← integral_finsetSum _ (fun j _ ↦ ((hp _ j).mul_const _).const_mul _)]
    rw [← integral_finsetSum _ fun i _ ↦ hI i]
    apply integral_congr_ae
    apply ae_of_all
    intro f
    change (∑ i,∑ j,x i*(f 1 i*f 1 j*x j))=(Λ f)^2
    rw [hΛ,dotProduct,pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change x i*(f 1 i*f 1 j*x j)=x i*f 1 i*(x j*f 1 j)
    ring
  let v (j : J) (i : I) := ∑ d : I,x d*w j d i
  let G (i : I) (f : P) := crossoverWeightedMeshPath a b (fun j ↦ v j i) f 1
  have hG₀ (i : I) : Continuous (fun f : P ↦ crossoverWeightedMeshPath a b (fun j ↦ v j i) f) := by
    have h : Continuous (fun f : P ↦ ((a,b,fun j ↦ v j i),f)) := continuous_const.prodMk continuous_id
    exact continuous_crossoverWeightedMeshPath.comp h
  have hG (i : I) : MemLp (G i) 2 (ρ:Measure P) := by
    let Q₀ := crossoverBrownianMeshLaw t a b (fun j ↦ v j i)
    let _ : IsGaussian (Q₀:Measure P) := isGaussian_crossoverBrownianMeshLaw t a b (fun j ↦ v j i)
    let F : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ 1
    have h : MemLp (F:P→ℝ) 2 (Q₀:Measure P) := IsGaussian.memLp_two_id.continuousLinearMap_comp F
    rw [show (Q₀:Measure P)=(ρ:Measure P).map (crossoverWeightedMeshPath a b (fun j ↦ v j i)) from
      ProbabilityMeasure.toMeasure_map _] at h
    exact h.comp_of_map (hG₀ i).measurable.aemeasurable
  have hRead : (Λ:V→ℝ) ∘ T=(∑ i,fun f : I→P ↦ G i (f i)) := by
    funext f
    rw [Function.comp_apply,hΛ,Finset.sum_apply]
    exact crossoverMatrixMeshPath_endpoint_dotProduct a b w x f
  have hVar : variance (Λ:V→ℝ) (Q:Measure V)=∑ i,variance (G i) (ρ:Measure P) := by
    rw [hLaw,variance_map Λ.continuous.measurable.aemeasurable T.continuous.measurable.aemeasurable,hRead]
    exact variance_sum_pi hG
  have hLower (i : I) : t*(∑ j,v j i*((b j:ℝ)-(a j:ℝ)))^2≤variance (G i) (ρ:Measure P) := by
    let Q₀ := crossoverBrownianMeshLaw t a b (fun j ↦ v j i)
    have h := crossoverBrownianMeshLaw_endpointVariance_ge ht a b (fun j ↦ v j i)
    have hMap : (Q₀:Measure P)=(ρ:Measure P).map (crossoverWeightedMeshPath a b (fun j ↦ v j i)) :=
      ProbabilityMeasure.toMeasure_map _
    rw [show (crossoverBrownianMeshLaw t a b (fun j ↦ v j i):Measure P)=_ from hMap,
      variance_map (ContinuousMap.measurable_eval _).aemeasurable (hG₀ i).measurable.aemeasurable] at h
    exact h
  have hB (i : I) : ∑ j,v j i*((b j:ℝ)-(a j:ℝ))=(Bᵀ *ᵥ x) i := by
    simp only [B,v,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hQuad]
  have hLp := hall.continuousLinearMap_comp Λ
  have hv := variance_eq_sub hLp
  rw [hVar] at hv
  have hSum : (∑ i : I,t*((Bᵀ *ᵥ x) i)^2)≤∑ i,variance (G i) (ρ:Measure P) :=
    Finset.sum_le_sum fun i _ ↦ (hB i) ▸ hLower i
  exact hSum.trans (hv.trans_le (sub_le_self _ (sq_nonneg _)))

set_option maxHeartbeats 13800000 in
theorem crossoverBrownianMatrixMesh_endpoint_posDef {t : ℝ} (ht : 0<t)
    (a b : J→unitInterval) (w : J→R)
    (hEnd : IsUnit (∑ j,((b j:ℝ)-(a j:ℝ)) • w j).det) :
    let Q := (ProbabilityMeasure.pi (fun _ : I ↦ crossoverBrownianFreeDriverLaw t)).map
      (crossoverMatrixMeshPath a b w)
    ((crossoverMatrixRowEndpointCrossMoment Q) 1).PosDef := by
  intro Q
  let C := crossoverMatrixRowEndpointCrossMoment Q 1
  let B : R := ∑ j,((b j:ℝ)-(a j:ℝ)) • w j
  obtain ⟨hHerm,hLower⟩ := crossoverBrownianMatrixMesh_endpoint_quadratic_lower ht.le a b w
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hHerm
  intro x hx
  have hInj : Function.Injective (Bᵀ *ᵥ ·) := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose]; exact hEnd))
  have hNonzero : Bᵀ *ᵥ x≠0 := by
    intro h0
    apply hx
    exact hInj (h0.trans (Matrix.mulVec_zero _).symm)
  have hSome : ∃ i,(Bᵀ *ᵥ x) i≠0 := by
    by_contra! h
    exact hNonzero (funext h)
  obtain ⟨i,hi⟩ := hSome
  have hPos : 0<∑ i : I, t*((Bᵀ *ᵥ x) i)^2 :=
    Finset.sum_pos' (fun _ _ ↦ mul_nonneg ht.le (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos ht (sq_pos_of_ne_zero hi)⟩
  rw [star_trivial]
  exact hPos.trans_le (hLower x)

end NHBandPoisson
