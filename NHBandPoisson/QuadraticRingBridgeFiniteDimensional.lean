module

public import NHBandPoisson.QuadraticRingBridgeCovarianceLimit
public import NHBandPoisson.WeightedSphericalPowerMomentLimit

/-! Finite-dimensional Brownian bridge convergence in the Gaussian
quadratic approximation to the ring log-mass increments. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace Topology

namespace NHBandPoisson

variable {I : Type*}

def quadraticRingPrefixReadout {ℓ : ℕ} (j : I → Fin ℓ) (c : ℝ) :
    EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ c •
      innerSL ℝ (WithLp.toLp 2 (centeredIndicatorDirection (prefixBonds (j i))).val))

theorem quadraticRingPrefixReadout_apply {ℓ : ℕ} (j : I → Fin ℓ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin ℓ)) (i : I) :
    quadraticRingPrefixReadout j c x i = c*quadraticRingPrefix (j i) x := by
  rw [quadraticRingPrefix_eq_inner]
  rfl

variable [Fintype I]

def quadraticRingPrefixReadoutLaw (q W : ℝ) {ℓ : ℕ} (j : I → Fin ℓ) (c : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ I) :=
  let μ := quadraticRingReferenceGaussian q W ℓ
  let T := quadraticRingPrefixReadout j c
  let _ : IsProbabilityMeasure μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  ⟨μ.map T,(Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr inferInstance⟩

def quadraticRingPrefixCovariance (q W : ℝ) {ℓ : ℕ} (j : I → Fin ℓ) (c : ℝ) : Matrix I I ℝ :=
  let A : Matrix I (Fin ℓ) ℝ := Matrix.of fun i k ↦ (centeredIndicatorDirection (prefixBonds (j i))).val k
  (c^2/W) • (A*(flatScorePrecision q ℓ)⁻¹*Aᴴ)

theorem posSemidef_quadraticRingPrefixCovariance {q δ W : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) {ℓ : ℕ}
    (j : I → Fin ℓ) (c : ℝ) :
    (quadraticRingPrefixCovariance q W j c).PosSemidef := by
  unfold quadraticRingPrefixCovariance
  have h := (posDef_flatScorePrecision hq hδ hδ' hBulk ℓ).inv.posSemidef
  exact (h.mul_mul_conjTranspose_same _).smul (div_nonneg (sq_nonneg c) hW.le)

omit [Fintype I] in
theorem quadraticRingPrefixCovariance_eq_cov {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) {ℓ : ℕ}
    (j : I → Fin ℓ) (c : ℝ) (i k : I) :
    quadraticRingPrefixCovariance q W j c i k =
      c^2 * cov[quadraticRingPrefix (j i),quadraticRingPrefix (j k);quadraticRingReferenceGaussian q W ℓ] := by
  rw [covariance_quadraticRingPrefix hq hδ hδ' hBulk hW]
  unfold quadraticRingPrefixCovariance
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.conjTranspose_apply,star_trivial,Matrix.mulVec, dotProduct]
  ring

variable [DecidableEq I]

set_option maxHeartbeats 4200000 in
theorem quadraticRingPrefixReadoutLaw_eq_gaussian {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) {ℓ : ℕ}
    (j : I → Fin ℓ) (c : ℝ) :
    quadraticRingPrefixReadoutLaw q W j c =
      zeroMeanMultivariateGaussianLaw (quadraticRingPrefixCovariance q W j c) := by
  let T := quadraticRingPrefixReadout j c
  let μ := quadraticRingReferenceGaussian q W ℓ
  let K := quadraticRingPrefixCovariance q W j c
  have hK : K.PosSemidef := posSemidef_quadraticRingPrefixCovariance hq hδ hδ' hBulk hW j c
  let _ : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  have hμ : ∫ x, x ∂μ = 0 := by unfold μ quadraticRingReferenceGaussian; exact integral_id_multivariateGaussian
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map T = multivariateGaussian (0 : EuclideanSpace ℝ I) K
  apply IsGaussian.ext
  · simp only [id_eq,integral_id_multivariateGaussian]
    rw [T.integral_id_map,hμ,map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i k ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov,covariance_map]
  · have h (i : I) : (fun x : EuclideanSpace ℝ I ↦ ⟪(EuclideanSpace.basisFun I ℝ).toBasis i,x⟫) ∘ T =
        fun x ↦ c*quadraticRingPrefix (j i) x := by
      funext x
      simp [PiLp.inner_apply,T,quadraticRingPrefixReadout_apply]
    rw [h,h,covariance_const_mul_left,covariance_const_mul_right,
      covarianceBilin_multivariateGaussian hK]
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
      EuclideanSpace.single,PiLp.ofLp_single,single_one_dotProduct,Matrix.mulVec_single_one]
    change c*(c*cov[quadraticRingPrefix (j i),quadraticRingPrefix (j k);μ]) = K i k
    rw [show K i k = c^2*cov[quadraticRingPrefix (j i),quadraticRingPrefix (j k);μ] from
      quadraticRingPrefixCovariance_eq_cov hq hδ hδ' hBulk hW j c i k]
    ring
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact T.continuous.measurable.aemeasurable
  · exact IsGaussian.memLp_two_id

theorem tendsto_quadraticRingPrefixReadoutLaw_bridge {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (j : ∀ n, I → Fin (L n)) (t : I → ℝ)
    (hj : ∀ i, Tendsto (fun n ↦ ((j n i).val : ℝ)/(L n : ℝ)) atTop (𝓝 (t i))) :
    Tendsto (fun n ↦ quadraticRingPrefixReadoutLaw q (W n) (j n) (Real.sqrt (W n/(L n : ℝ))))
      atTop (𝓝 (zeroMeanMultivariateGaussianLaw
        (Matrix.of fun i k ↦ unitIntervalBridgeCovarianceKernel (t i) (t k)/(2*(1-q)/3)))) := by
  let c (n : ℕ) := Real.sqrt (W n/(L n : ℝ))
  let A (n : ℕ) := quadraticRingPrefixCovariance q (W n) (j n) (c n)
  let B : Matrix I I ℝ := Matrix.of fun i k ↦ unitIntervalBridgeCovarianceKernel (t i) (t k)/(2*(1-q)/3)
  have hA (n : ℕ) : (A n).PosSemidef :=
    posSemidef_quadraticRingPrefixCovariance hq hδ hδ' hBulk (hW n) (j n) (c n)
  have hE (i k : I) : Tendsto (fun n ↦ A n i k) atTop (𝓝 (B i k)) := by
    have h := tendsto_scaled_covariance_quadraticRingPrefix hq hδ hδ' hBulk L hL W hW
      (fun n ↦ j n i) (fun n ↦ j n k) (hj i) (hj k)
    refine h.congr fun n ↦ ?_
    unfold A c
    rw [quadraticRingPrefixCovariance_eq_cov hq hδ hδ' hBulk (hW n),
      Real.sq_sqrt (div_nonneg (hW n).le (Nat.cast_nonneg _))]
  have hC : Tendsto A atTop (𝓝 B) := tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (hE i)
  have hB : B.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hC (Eventually.of_forall hA)
  have h := tendsto_zeroMeanMultivariateGaussian_of_entrywise A B hA hB hE
  exact h.congr fun n ↦ (quadraticRingPrefixReadoutLaw_eq_gaussian hq hδ hδ' hBulk (hW n) (j n) (c n)).symm

end NHBandPoisson
