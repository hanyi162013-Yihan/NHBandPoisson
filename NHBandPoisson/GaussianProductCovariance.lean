module

public import NHBandPoisson.EuclideanGaussianReindex
public import NHBandPoisson.GroupedPowerGaussianIndependence

/-! A block-diagonal Gaussian covariance corresponds to independent
Euclidean vectors with the prescribed covariance in each block. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

def rankBlockCovarianceMatrix (K : G → GaussianCovarianceCone I) : Matrix (G × I) (G × I) ℝ :=
  fun a b ↦ if a.1 = b.1 then (K a.1).val a.2 b.2 else 0

theorem posSemidef_rankBlockCovarianceMatrix (K : G → GaussianCovarianceCone I) :
    (rankBlockCovarianceMatrix K).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    rintro ⟨a, i⟩ ⟨b, j⟩
    by_cases h : a = b
    · subst b
      simpa only [rankBlockCovarianceMatrix, ite_true] using (K a).property.isHermitian.apply i j
    · simp only [rankBlockCovarianceMatrix, ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  · intro v
    have hRow (a : G) (i : I) :
        (rankBlockCovarianceMatrix K *ᵥ v) (a, i) = ((K a).val *ᵥ fun j ↦ v (a, j)) i := by
      unfold Matrix.mulVec dotProduct
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp only [rankBlockCovarianceMatrix, ite_true]
      · intro b _ hb
        simp only [rankBlockCovarianceMatrix, ite_eq_right (Ne.symm hb), zero_mul, Finset.sum_const_zero]
      · exact fun h ↦ (h (Finset.mem_univ a)).elim
    rw [star_trivial]
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    apply Finset.sum_nonneg
    intro a _
    have hNonneg := (K a).property.dotProduct_mulVec_nonneg (fun i ↦ v (a, i))
    simpa only [star_trivial, dotProduct, hRow] using hNonneg

def rankBlockCovariance (K : G → GaussianCovarianceCone I) : GaussianCovarianceCone (G × I) :=
  ⟨rankBlockCovarianceMatrix K, posSemidef_rankBlockCovarianceMatrix K⟩

theorem continuous_rankBlockCovariance : Continuous (rankBlockCovariance (G := G) (I := I)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  by_cases h : a.1 = b.1
  · have hEval : Continuous (fun A : Matrix I I ℝ ↦ A a.2 b.2) :=
      (continuous_apply b.2).comp (continuous_apply a.2)
    simpa only [rankBlockCovarianceMatrix, ite_eq_left h, Function.comp_def] using
      hEval.comp (continuous_subtype_val.comp (continuous_apply a.1))
  · simp only [rankBlockCovarianceMatrix, ite_eq_right h]
    exact continuous_const

def splitGaussianRanks (x : EuclideanSpace ℝ (G × I)) (a : G) : EuclideanSpace ℝ I :=
  euclideanCoordinateReadout (Prod.mk a) x

theorem continuous_splitGaussianRanks : Continuous (splitGaussianRanks (G := G) (I := I)) :=
  continuous_pi fun a ↦ (euclideanCoordinateReadout (Prod.mk a)).continuous

set_option maxHeartbeats 1500000 in
theorem measurePreserving_splitGaussianRanks (K : G → GaussianCovarianceCone I) :
    MeasurePreserving (splitGaussianRanks (G := G) (I := I))
      (multivariateGaussian 0 (rankBlockCovariance K).val)
      (Measure.pi fun a ↦ multivariateGaussian 0 (K a).val) := by
  let V := EuclideanSpace ℝ (G × I)
  let μ : Measure V := multivariateGaussian 0 (rankBlockCovariance K).val
  let F : V →ₗ[ℝ] (G → I → ℝ) :=
    { toFun := fun x a i ↦ x (a, i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L := F.toContinuousLinearMap
  have hG : HasGaussianLaw (fun (x : V) (a : G) (i : I) ↦ x (a, i)) μ :=
    IsGaussian.hasGaussianLaw_id.map_of_measurable L L.continuous.measurable
  have hInd : iIndepFun (fun a (x : V) (i : I) ↦ x (a, i)) μ := by
    apply hG.iIndepFun_of_covariance_eval
    intro a b hab i j
    change cov[(fun x : V ↦ x (a, i)), (fun x : V ↦ x (b, j)); μ] = 0
    rw [covariance_eval_multivariateGaussian (rankBlockCovariance K).property]
    exact if_neg hab
  have hInd' : iIndepFun (fun a (x : V) ↦ splitGaussianRanks x a) μ :=
    hInd.comp (fun _ ↦ WithLp.toLp 2) (fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable)
  have hMap (a : G) : μ.map (fun x ↦ splitGaussianRanks x a) = multivariateGaussian 0 (K a).val := by
    have h := (measurePreserving_euclideanCoordinateReadout_multivariateGaussian (Prod.mk a) (0 : V)
      (rankBlockCovariance K).property).map_eq
    rw [map_zero] at h
    change μ.map (fun x ↦ splitGaussianRanks x a) = multivariateGaussian 0 (K a).val
    exact h.trans (congrArg (multivariateGaussian (0 : EuclideanSpace ℝ I)) (by
      ext i j
      simp only [Matrix.submatrix_apply, rankBlockCovariance, rankBlockCovarianceMatrix, ite_true]))
  refine ⟨continuous_splitGaussianRanks.measurable, ?_⟩
  have h := hInd'.map_fun_eq_pi_map (fun a ↦ (euclideanCoordinateReadout (Prod.mk a)).continuous.measurable.aemeasurable)
  change μ.map (fun (x : V) a ↦ euclideanCoordinateReadout (Prod.mk a) x) = _
  rw [h]
  apply congrArg Measure.pi
  exact funext hMap

end NHBandPoisson
