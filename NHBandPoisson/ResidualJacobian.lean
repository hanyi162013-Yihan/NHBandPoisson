module

public import NHBandPoisson.ChartJacobian

/-! A complex matrix for the derivative of the pinned eigenpair residual. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The pinned coordinate is replaced by zero in vector variations. -/
def pinnedTangentMatrix (i : Site W ℓ) : BandMatrix W ℓ :=
  Matrix.diagonal fun j ↦ if j = i then 0 else 1

/-- The complex derivative in coordinates consisting of the eigenvalue and all
unfixed coordinates of the pinned eigenvector. -/
noncomputable def pinnedResidualJacobianMatrix (A : BandMatrix W ℓ) (i : Site W ℓ)
    (x : BandVector W ℓ) : BandMatrix W ℓ :=
  (A - x i • 1) * pinnedTangentMatrix i -
    Matrix.vecMulVec (pinnedVector i x) (Pi.single i 1)

private noncomputable def mulVecReal (A : BandMatrix W ℓ) :
    BandVector W ℓ →L[ℝ] BandVector W ℓ :=
  A.mulVecLin.toContinuousLinearMap.restrictScalars ℝ

private theorem mulVecReal_apply (A : BandMatrix W ℓ) (x : BandVector W ℓ) :
    mulVecReal A x = A *ᵥ x := rfl

private theorem hasFDerivAt_pinnedVector (i : Site W ℓ) (x : BandVector W ℓ) :
    HasFDerivAt (pinnedVector i) (mulVecReal (pinnedTangentMatrix i)) x := by
  have h := (mulVecReal (pinnedTangentMatrix i)).hasFDerivAt (x := x)
  convert h.add_const (pinnedVector i 0) using 1
  funext y j
  simp only [pinnedTangentMatrix, pinnedVector, mulVecReal_apply, Pi.add_apply,
    Matrix.mulVec_diagonal]
  by_cases hj : j = i <;> simp [hj]

/-- The residual derivative is complex-linear. -/
theorem fderiv_pinnedResidual_apply (A : BandMatrix W ℓ) (i : Site W ℓ)
    (x h : BandVector W ℓ) :
    fderiv ℝ (pinnedResidual A i) x h = pinnedResidualJacobianMatrix A i x *ᵥ h := by
  have hv := hasFDerivAt_pinnedVector i x
  let e : BandVector W ℓ →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hz : HasFDerivAt (fun y : BandVector W ℓ ↦ y i)
      e x := e.hasFDerivAt
  have hder := ((mulVecReal A).hasFDerivAt.comp x hv).sub (hz.smul hv)
  have he : (⇑(mulVecReal A) ∘ pinnedVector i -
      (fun y : BandVector W ℓ ↦ y i) • pinnedVector i) = pinnedResidual A i := by
    funext y j
    rfl
  rw [he] at hder
  rw [hder.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_apply, mulVecReal_apply, e]
  rw [pinnedResidualJacobianMatrix, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  have hpin : Pi.single i (1 : ℂ) ⬝ᵥ h = h i := by
    simp [dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  have hop : MulOpposite.op (h i) • pinnedVector i x = h i • pinnedVector i x := by
    funext j
    exact mul_comm _ _
  rw [hpin, hop]
  abel

/-- The absolute real Jacobian equals the squared modulus of the complex determinant. -/
theorem pinnedResidual_abs_det_fderiv (A : BandMatrix W ℓ) (i : Site W ℓ)
    (x : BandVector W ℓ) :
    |(fderiv ℝ (pinnedResidual A i) x).det| = ‖(pinnedResidualJacobianMatrix A i x).det‖ ^ 2 := by
  let J := pinnedResidualJacobianMatrix A i x
  have h : fderiv ℝ (pinnedResidual A i) x = mulVecReal J := by
    ext y j
    exact congrFun (fderiv_pinnedResidual_apply A i x y) j
  rw [h]
  change |LinearMap.det (J.toLin'.restrictScalars ℝ)| = ‖J.det‖ ^ 2
  rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_eq]
  change |Complex.normSq J.det| = ‖J.det‖ ^ 2
  rw [Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

theorem continuous_pinnedResidualJacobianMatrix (i : Site W ℓ) :
    Continuous (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ pinnedResidualJacobianMatrix p.1 i p.2) := by
  unfold pinnedResidualJacobianMatrix
  apply Continuous.sub
  · exact (continuous_fst.sub
      (((continuous_apply i).comp continuous_snd).smul continuous_const)).mul continuous_const
  · apply continuous_matrix
    intro j k
    change Continuous (fun p : BandMatrix W ℓ × BandVector W ℓ ↦
      pinnedVector i p.2 j * (Pi.single i (1 : ℂ) : BandVector W ℓ) k)
    exact ((continuous_apply j).comp ((continuous_pinnedVector i).comp continuous_snd)).mul_const _

theorem pinnedResidualJacobianMatrix_apply (A : BandMatrix W ℓ) (i : Site W ℓ)
    (x : BandVector W ℓ) (j k : Site W ℓ) :
    pinnedResidualJacobianMatrix A i x j k =
      if k = i then -pinnedVector i x j else A j k - (if j = k then x i else 0) := by
  unfold pinnedResidualJacobianMatrix pinnedTangentMatrix
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Pi.single_apply]
  by_cases h : k = i <;> simp [h]

end NHBandPoisson
