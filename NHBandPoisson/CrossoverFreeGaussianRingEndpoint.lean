module

public import NHBandPoisson.QuadraticOpenBulkPrefixPath
public import NHBandPoisson.CyclicGaussianBridgeVaryingEnergy

/-! In the free cyclic Gaussian law the constant mode is independent
of the centered path, and the endpoint has its exact diffusion variance. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace ProbabilityTheory NNReal

namespace NHBandPoisson

local notation "E[" l "]" => EuclideanSpace ℝ (Fin (l+1))

private theorem flatScorePrecision_inv_mulVec_constant_mode {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (l : ℕ) :
    (flatScorePrecision q (l+1))⁻¹ *ᵥ (fun _ ↦ 1)=fun _ ↦ (2*(1-q)/3)⁻¹ := by
  let a := 2*(1-q)/3
  let A := flatScorePrecision q (l+1)
  have ha : 0<a := by unfold a; linarith
  have he : A *ᵥ (fun _ ↦ a⁻¹)=fun _ ↦ 1 := by
    rw [flatScorePrecision_mulVec]
    funext i
    rw [flatScoreLinear_apply]
    simp only [sub_self,add_zero,mul_zero]
    exact mul_inv_cancel₀ ha.ne'
  change A⁻¹ *ᵥ (fun _ ↦ 1)=fun _ ↦ a⁻¹
  rw [← he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A
    ((Matrix.isUnit_iff_isUnit_det A).mp (posDef_flatScorePrecision hq hδ hδ' hBulk _).isUnit),
    Matrix.one_mulVec]

theorem indepFun_quadraticRingCenteredPath_endpoint {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (l : ℕ) (c : ℝ) :
    IndepFun (quadraticRingInterpolatedPath (l+1) c) (quadraticOpenEndpointSum l)
      (quadraticRingReferenceGaussian q W (l+1)) := by
  let K : Matrix (Fin (l+1)) (Fin (l+1)) ℝ := W⁻¹ • (flatScorePrecision q (l+1))⁻¹
  let μ := quadraticRingReferenceGaussian q W (l+1)
  let T := quadraticRingInterpolatedPath (l+1) c
  let S := quadraticOpenEndpointSum l
  let u : E[l] := WithLp.toLp 2 (fun _ ↦ 1)
  letI : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  have hK : K.PosSemidef := (posDef_flatScorePrecision hq hδ hδ' hBulk _).inv.posSemidef.smul
    (inv_nonneg.mpr hW.le)
  have hG : HasGaussianLaw (fun x ↦ (T x,S x)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun (T.prod S)
  apply hG.indepFun_of_covariance_strongDual
  intro L₁ L₂
  let v : E[l] := (InnerProductSpace.toDual ℝ E[l]).symm (L₁.comp T)
  have hT (x : E[l]) : (L₁ ∘ T) x=⟪v,x⟫_ℝ :=
    (InnerProductSpace.toDual_symm_apply (𝕜:=ℝ) (x:=x) (y:=L₁.comp T)).symm
  have hzero : (∑ i,v i)=0 := by
    have h := hT u
    have hd : T u=0 := quadraticRingInterpolatedPath_const (l+1) c 1
    rw [Function.comp_apply,hd,map_zero,real_inner_comm] at h
    change 0=quadraticOpenEndpointSum l v at h
    exact (quadraticOpenEndpointSum_apply l v).symm.trans h.symm
  have hS (x : E[l]) : (L₂ ∘ S) x=L₂ 1*⟪u,x⟫_ℝ := by
    calc
      _ = L₂ (S x • (1:ℝ)) := by simp
      _ = _ := by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  rw [funext hT,funext hS,covariance_const_mul_right,← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
  change L₂ 1*covarianceBilin (multivariateGaussian 0 K) v u=0
  rw [covarianceBilin_multivariateGaussian hK]
  change L₂ 1*(v.ofLp ⬝ᵥ (K *ᵥ (fun _ ↦ 1)))=0
  unfold K
  rw [Matrix.smul_mulVec,dotProduct_smul,flatScorePrecision_inv_mulVec_constant_mode hq hδ hδ' hBulk]
  simp only [dotProduct,← Finset.sum_mul]
  change L₂ 1*(W⁻¹ • ((∑ i,v i)*(2*(1-q)/3)⁻¹))=0
  rw [hzero,zero_mul,smul_zero,mul_zero]

theorem map_quadraticRingReferenceGaussian_endpoint {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (l : ℕ) :
    (quadraticRingReferenceGaussian q W (l+1)).map (quadraticOpenEndpointSum l)=
      gaussianReal 0 (3*((l+1:ℕ):ℝ)/(2*W*(1-q))).toNNReal := by
  let K : Matrix (Fin (l+1)) (Fin (l+1)) ℝ := W⁻¹ • (flatScorePrecision q (l+1))⁻¹
  let μ := quadraticRingReferenceGaussian q W (l+1)
  let T := quadraticOpenEndpointSum l
  let v : E[l] := WithLp.toLp 2 (fun _ ↦ 1)
  letI : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  have hK : K.PosSemidef :=
    (posDef_flatScorePrecision hq hδ hδ' hBulk _).inv.posSemidef.smul (inv_nonneg.mpr hW.le)
  have hMean : (∫ x,T x ∂μ)=0 := by
    rw [show (∫ x,T x ∂μ)=T (∫ x,x ∂μ) from T.integral_comp_comm IsGaussian.integrable_id]
    have hμ : (∫ x,x ∂μ)=0 := integral_id_multivariateGaussian
    rw [hμ,map_zero]
  have hVar : variance (fun x ↦ T x) μ=3*((l+1:ℕ):ℝ)/(2*W*(1-q)) := by
    rw [← covariance_self T.continuous.measurable.aemeasurable]
    change cov[fun x ↦ ⟪v,x⟫_ℝ,fun x ↦ ⟪v,x⟫_ℝ; multivariateGaussian 0 K]=_
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,covarianceBilin_multivariateGaussian hK]
    change (fun _ : Fin (l+1) ↦ (1:ℝ)) ⬝ᵥ (K *ᵥ (fun _ ↦ 1))=_
    unfold K
    rw [Matrix.smul_mulVec,dotProduct_smul,flatScorePrecision_inv_mulVec_constant_mode hq hδ hδ' hBulk]
    simp only [smul_eq_mul,dotProduct,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hW.ne',show 1-q≠0 by linarith]
  change μ.map T=_
  rw [IsGaussian.map_eq_gaussianReal T,hMean,hVar]

end NHBandPoisson
