module

public import NHBandPoisson.CrossoverBrownianShearGramCovariance
public import NHBandPoisson.CrossoverShearFiberEndpoint
public import NHBandPoisson.GaussianLawFromCoordinateMoments
public import NHBandPoisson.GaussianPrecisionDensity
public import NHBandPoisson.WeightedSphericalPowerMomentLimit

/-! A continuum shear row has the absolute Lebesgue endpoint density
of a centered Gaussian with the integrated Gram covariance. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "E[" k "]" => EuclideanSpace ℝ I[k]
local notation "V[" k "]" => C(unitInterval,E[k])

set_option maxHeartbeats 8400000 in
theorem map_crossoverBrownianShearMeshFiber_endpoint (k m : ℕ) {T : ℝ} (hT : 0≤T)
    (w : unitInterval→M[k]) :
    let P := crossoverBrownianShearMeshFiberLaw k m T w
    P.map (fun f : V[k] ↦ f 1)=zeroMeanMultivariateGaussianLaw (crossoverMatrixRowEndpointCrossMoment P 1) := by
  intro P
  let a (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
  let b (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
  let B (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (a j))ᴴ
  let S := T • ∑ j,((b j:ℝ)-(a j:ℝ)) • (B j*(B j)ᵀ)
  let E := ContinuousMap.evalCLM (R:=ℝ) (M:=E[k]) (1:unitInterval)
  let μ := (P:Measure V[k]).map E
  have ha {i j : Fin (m+2)} (h : i≤j) : crossoverGridEndpoint m i≤crossoverGridEndpoint m j := by
    change (i.val:ℝ)/(m+1:ℝ)≤(j.val:ℝ)/(m+1:ℝ)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have hab (i : Fin (m+1)) : a i≤b i := ha (Nat.le_succ i.val)
  have hDisjoint : Pairwise (fun i j ↦ b i≤a j∨b j≤a i) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (ha (show i.succ ≤ j.castSucc from h))
    · exact Or.inr (ha (show j.succ ≤ i.castSucc from h))
  let _ : IsGaussian (P:Measure V[k]) := isGaussian_crossoverBrownianMatrixMeshLaw T a b B
  let _ : IsGaussian μ := by unfold μ; infer_instance
  have hMean (i : I[k]) : (∫ x : E[k],x i ∂μ)=0 := by
    rw [show μ=(P:Measure V[k]).map E from rfl,
      integral_map E.continuous.measurable.aemeasurable
        (PiLp.continuous_apply 2 _ i).measurable.aestronglyMeasurable]
    exact integral_crossoverBrownianMatrixMesh_endpoint hT a b B i
  have hCov (i j : I[k]) : cov[fun x : E[k] ↦ x i,fun x : E[k] ↦ x j;μ]=S i j := by
    rw [show μ=(P:Measure V[k]).map E from rfl,
      covariance_map_fun (PiLp.continuous_apply 2 _ i).measurable.aestronglyMeasurable
        (PiLp.continuous_apply 2 _ j).measurable.aestronglyMeasurable E.continuous.measurable.aemeasurable]
    exact covariance_crossoverBrownianMatrixMesh_endpoint hT a b B hab hDisjoint i j
  have hS : crossoverMatrixRowEndpointCrossMoment P 1=S :=
    crossoverMatrixRowEndpointCrossMoment_brownianMesh hT a b B hab hDisjoint
  apply ProbabilityMeasure.toMeasure_injective
  rw [hS]
  exact gaussianLaw_eq_multivariateGaussian_of_coordinates μ S hMean hCov

theorem posSemidef_crossoverBrownianShearMeshFiber_endpoint (k m : ℕ) {T : ℝ} (hT : 0≤T)
    (w : unitInterval→M[k]) :
    (crossoverMatrixRowEndpointCrossMoment (crossoverBrownianShearMeshFiberLaw k m T w) 1).PosSemidef := by
  rw [crossoverBrownianShearMeshFiber_endpoint_gram k m hT w]
  apply Matrix.PosSemidef.smul _ (div_nonneg hT (by positivity))
  apply Matrix.posSemidef_sum
  intro i _
  let A := gaussianComplexMatrixRealification ((w (crossoverGridEndpoint m i.castSucc))ᴴ)
  have hTranspose : Aᴴ=Aᵀ := by
    ext r s
    exact star_trivial _
  have h : gaussianComplexMatrixRealification
      ((w (crossoverGridEndpoint m i.castSucc))ᴴ*w (crossoverGridEndpoint m i.castSucc))=A*Aᴴ := by
    rw [hTranspose]
    dsimp only [A]
    rw [gaussianComplexMatrixRealification_mul,← gaussianComplexMatrixRealification_conjTranspose,
      conjTranspose_conjTranspose]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose A

set_option maxHeartbeats 9500000 in
theorem map_crossoverBrownianShearFiber_endpoint (k : ℕ) {T : ℝ} (hT : 0<T)
    (w : unitInterval→M[k]) (hw : Continuous w) {P : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P)) :
    P.map (fun f : V[k] ↦ f 1)=zeroMeanMultivariateGaussianLaw (T • crossoverBrownianShearIntegratedGram k w) := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ:Set unitInterval).Nonempty)
    (continuous_norm.comp hw).continuousOn
  obtain ⟨C,hC,hFour⟩ := exists_crossoverBrownianShearMesh_path_fourth_le k hT
  have hMom := hFour (norm_nonneg (w u)) w (fun s ↦ hu (mem_univ s))
  let Q n := crossoverBrownianShearMeshFiberLaw k n T w
  let A n := crossoverMatrixRowEndpointCrossMoment (Q n) 1
  let B := T • crossoverBrownianShearIntegratedGram k w
  have hCov : Tendsto A atTop (𝓝 B) := by
    have h := (continuous_eval_const (1:unitInterval)).continuousAt.tendsto.comp
      (tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth hWeak (Eventually.of_forall hMom))
    rwa [crossoverBrownianShearFiber_endpoint_gram k hT w hw hWeak] at h
  have hA (n : ℕ) : (A n).PosSemidef := posSemidef_crossoverBrownianShearMeshFiber_endpoint k n hT.le w
  have hB : B.PosSemidef :=
    Matrix.posSemidef_is_closed.mem_of_tendsto hCov (Eventually.of_forall hA)
  have hEntry (i j : I[k]) : Tendsto (fun n ↦ A n i j) atTop (𝓝 (B i j)) := by
    have h : Continuous (fun H : R[k] ↦ H i j) := (continuous_apply j).comp (continuous_apply i)
    exact h.continuousAt.tendsto.comp hCov
  have hGram := tendsto_zeroMeanMultivariateGaussian_of_entrywise A B hA hB hEntry
  have hLaw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak
    (continuous_eval_const (1:unitInterval))
  exact tendsto_nhds_unique hLaw (hGram.congr fun n ↦ (map_crossoverBrownianShearMeshFiber_endpoint k n hT.le w).symm)

def crossoverShearEndpointDensity {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  (Real.sqrt A.det)⁻¹*(Real.sqrt (2*Real.pi))⁻¹^Fintype.card I*
    Real.exp (-(x ⬝ᵥ A⁻¹ *ᵥ x)/2)

theorem map_crossoverBrownianShearFiber_endpoint_eq_density (k : ℕ) {T : ℝ} (hT : 0<T)
    (w : unitInterval→M[k]) (hw : Continuous w) {P : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    (hPos : (T • crossoverBrownianShearIntegratedGram k w).PosDef) :
    let A := T • crossoverBrownianShearIntegratedGram k w
    ((P.map (fun f : V[k] ↦ f 1)):Measure E[k])=
      volume.withDensity (fun y ↦ ENNReal.ofReal (crossoverShearEndpointDensity A y)) := by
  intro A
  rw [map_crossoverBrownianShearFiber_endpoint k hT w hw hWeak]
  exact multivariateGaussian_zero_eq_precisionDensity hPos

theorem crossoverShearEndpointDensity_zero_ratio {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hB : B.PosSemidef) :
    crossoverShearEndpointDensity A 0/crossoverShearEndpointDensity B 0=
      crossoverGaussianReturnDensityRatio B A := by
  unfold crossoverShearEndpointDensity crossoverGaussianReturnDensityRatio
  simp only [WithLp.ofLp_zero,zero_dotProduct,neg_zero,zero_div,Real.exp_zero,mul_one]
  rw [mul_div_mul_right _ _ (by positivity : (Real.sqrt (2*Real.pi))⁻¹^Fintype.card I≠0),
    inv_div_inv,Real.sqrt_div hB.det_nonneg]

end NHBandPoisson
