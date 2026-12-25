module

public import NHBandPoisson.WeightedSphericalPowerMomentApproximation
public import NHBandPoisson.WeightedProductCovariance
public import Mathlib.Analysis.Matrix.Order

/-! The weighted Gaussian comparison law retains the within-block
covariance multiplied entrywise by the Gram matrix of the weight rows. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def powerWeightGram (w : I → J → ℝ) : Matrix I I ℝ :=
  fun i k ↦ ∑ j, w i j * w k j

omit [DecidableEq I] in
theorem posSemidef_powerWeightGram (w : I → J → ℝ) : (powerWeightGram w).PosSemidef := by
  let A : Matrix I J ℝ := w
  have h : powerWeightGram w = A * Aᴴ := by
    ext i k
    change (∑ j, w i j * w k j) = (A * Aᴴ) i k
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    change w i j * w k j = A i j * star (A k j)
    rw [star_trivial]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose A

def weightedPowerMomentCovariance (p : I → ℕ) (w : I → J → ℝ) : Matrix I I ℝ :=
  sphericalPowerMomentCovariance p ⊙ powerWeightGram w

theorem posSemidef_weightedPowerMomentCovariance (p : I → ℕ) (w : I → J → ℝ) :
    (weightedPowerMomentCovariance p w).PosSemidef :=
  (posSemidef_sphericalPowerMomentCovariance p).hadamard (posSemidef_powerWeightGram w)

def coordinateMultiplier (a : I → ℝ) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i ↦ a i • (PiLp.proj 2 (fun _ : I ↦ ℝ) i :
      EuclideanSpace ℝ I →L[ℝ] ℝ)))

omit [Fintype I] [DecidableEq I] in
theorem coordinateMultiplier_apply (a : I → ℝ) (x : EuclideanSpace ℝ I) (i : I) :
    (coordinateMultiplier a x) i = a i * x i := rfl

omit [DecidableEq I] in
theorem hasGaussianLaw_coordinateWeightedProductSum_of_gaussian
    (μ : Measure (EuclideanSpace ℝ I)) [IsGaussian μ] (w : I → J → ℝ) :
    HasGaussianLaw (coordinateWeightedProductSum w (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I))
      (Measure.pi (fun _ : J ↦ μ)) := by
  let V := EuclideanSpace ℝ I
  let ν := Measure.pi (fun _ : J ↦ μ)
  let A (j : J) := coordinateMultiplier (fun i ↦ w i j)
  let Z (j : J) (u : J → V) := A j (u j)
  have hEval (j : J) : HasLaw (fun u : J → V ↦ u j) μ ν :=
    ⟨(measurePreserving_eval (fun _ : J ↦ μ) j).aemeasurable,
      (measurePreserving_eval (fun _ : J ↦ μ) j).map_eq⟩
  have hZ (j : J) : HasGaussianLaw (Z j) ν :=
    (hEval j).hasGaussianLaw.map_of_measurable (A j) (A j).continuous.measurable
  have hInd : iIndepFun Z ν :=
    iIndepFun_pi (X := fun j (x : V) ↦ A j x) (fun j ↦ (A j).continuous.measurable.aemeasurable)
  have hSum : coordinateWeightedProductSum w (id : V → V) = fun u ↦ ∑ j, Z j u := by
    funext u
    ext i
    let e : V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I ↦ ℝ) i
    change weightedProductSum (w i) (fun x : V ↦ x i) u = e (∑ j, Z j u)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (coordinateMultiplier_apply (fun i ↦ w i j) (u j) i).symm
  rw [hSum]
  exact hInd.hasGaussianLaw_fun_sum hZ

set_option maxHeartbeats 2000000 in
theorem coordinateWeightedProductSumLaw_multivariateGaussian
    (K : Matrix I I ℝ) (hK : K.PosSemidef) (w : I → J → ℝ) :
    coordinateWeightedProductSumLaw (multivariateGaussian 0 K) w measurable_id =
      ⟨multivariateGaussian (0 : EuclideanSpace ℝ I) (K ⊙ powerWeightGram w), inferInstance⟩ := by
  let V := EuclideanSpace ℝ I
  let μ := multivariateGaussian (0 : V) K
  let ν := Measure.pi (fun _ : J ↦ μ)
  let F := coordinateWeightedProductSum w (id : V → V)
  let Q := ν.map F
  let : IsGaussian Q := (hasGaussianLaw_coordinateWeightedProductSum_of_gaussian μ w).isGaussian_map
  have hF : Measurable F := measurable_coordinateWeightedProductSum w measurable_id
  apply ProbabilityMeasure.toMeasure_injective
  change Q = multivariateGaussian (0 : V) (K ⊙ powerWeightGram w)
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian']
    ext i
    let e : V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I ↦ ℝ) i
    change e (∫ x : V, x ∂Q) = 0
    rw [← e.integral_comp_id_comm IsGaussian.integrable_id]
    have he : Measurable (fun x : V ↦ x i) := (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable
    change (∫ x : V, (fun y : V ↦ y i) x ∂ν.map F) = 0
    rw [integral_map hF.aemeasurable he.aestronglyMeasurable]
    change (∫ u, weightedProductSum (w i) (fun x : V ↦ x i) u ∂ν) = 0
    rw [integral_weightedProductSum μ (w i) (memLp_multivariateGaussian_coordinate K i),
      integral_multivariateGaussian_coordinate, mul_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis (fun i k ↦ ?_)
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian (hK.hadamard (posSemidef_powerWeightGram w))]
    have hE (i : I) : (fun x : V ↦ ⟪(EuclideanSpace.basisFun I ℝ).toBasis i, x⟫) = fun x ↦ x i := by
      ext x
      simp [PiLp.inner_apply]
    rw [hE, hE]
    have he i : Measurable (fun x : V ↦ x i) := (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable
    change cov[fun x : V ↦ x i, fun x : V ↦ x k; ν.map F] = _
    rw [covariance_map_fun (he i).aestronglyMeasurable (he k).aestronglyMeasurable hF.aemeasurable]
    have h := covariance_coordinateWeightedProductSum μ w measurable_id (memLp_multivariateGaussian_coordinate K) i k
    change cov[fun x ↦ F x i, fun x ↦ F x k; ν] =
      (∑ j, w i j * w k j) * cov[fun x : V ↦ x i, fun x : V ↦ x k;
        multivariateGaussian (0 : V) K] at h
    rw [covariance_eval_multivariateGaussian hK] at h
    rw [h]
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change (∑ j, w i j * w k j) * K i k =
      Pi.single i (1 : ℝ) ⬝ᵥ (K ⊙ powerWeightGram w) *ᵥ Pi.single k (1 : ℝ)
    rw [single_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, one_mul]
    exact mul_comm _ _

theorem hasGaussianLaw_coordinateWeightedProductSum (p : I → ℕ) (w : I → J → ℝ) :
    HasGaussianLaw (coordinateWeightedProductSum w (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I))
      (Measure.pi (fun _ : J ↦ (sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I)))) :=
  hasGaussianLaw_coordinateWeightedProductSum_of_gaussian _ w

theorem coordinateWeightedProductSumLaw_sphericalPowerGaussian (p : I → ℕ) (w : I → J → ℝ) :
    coordinateWeightedProductSumLaw (sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I)) w measurable_id =
      ⟨multivariateGaussian (0 : EuclideanSpace ℝ I) (weightedPowerMomentCovariance p w), inferInstance⟩ :=
  coordinateWeightedProductSumLaw_multivariateGaussian _ (posSemidef_sphericalPowerMomentCovariance p) w

end NHBandPoisson
