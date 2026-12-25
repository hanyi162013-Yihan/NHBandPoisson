module

public import NHBandPoisson.ResidualJacobian
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Analysis.Matrix.Normed

/-! The complex derivative of the pinned residual when the matrix and
the pinned projective coordinates both vary. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def bandMatrixMulVecCLM (A : BandMatrix W ℓ) :
    BandVector W ℓ →L[ℂ] BandVector W ℓ :=
  A.mulVecLin.toContinuousLinearMap

noncomputable def bandMatrixMulVecAtCLM (v : BandVector W ℓ) :
    BandMatrix W ℓ →L[ℂ] BandVector W ℓ :=
  ((Matrix.mulVecBilin ℂ ℂ).flip v).toContinuousLinearMap

theorem hasFDerivAt_pinnedVector_complex (i : Site W ℓ) (x : BandVector W ℓ) :
    HasFDerivAt (pinnedVector i) (bandMatrixMulVecCLM (pinnedTangentMatrix i)) x := by
  have h := (bandMatrixMulVecCLM (pinnedTangentMatrix i)).hasFDerivAt (x := x)
  convert h.add_const (pinnedVector i 0) using 1
  funext y j
  change pinnedVector i y j = (pinnedTangentMatrix i *ᵥ y) j + pinnedVector i 0 j
  simp only [pinnedTangentMatrix,pinnedVector,Pi.add_apply,Matrix.mulVec_diagonal]
  by_cases hj : j=i <;> simp [hj]

theorem pinnedResidualJacobianMatrix_mulVec (A : BandMatrix W ℓ) (i : Site W ℓ)
    (x h : BandVector W ℓ) :
    pinnedResidualJacobianMatrix A i x *ᵥ h =
      A *ᵥ (pinnedTangentMatrix i *ᵥ h) -
      x i • (pinnedTangentMatrix i *ᵥ h) - h i • pinnedVector i x := by
  rw [pinnedResidualJacobianMatrix,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
  have hpin : Pi.single i (1 : ℂ) ⬝ᵥ h = h i := by
    simp [dotProduct,Pi.single_apply,Finset.sum_ite_eq']
  have hop : MulOpposite.op (h i) • pinnedVector i x = h i • pinnedVector i x := by
    funext j
    exact mul_comm _ _
  rw [hpin,hop]

set_option maxHeartbeats 700000 in
theorem hasFDerivAt_pinnedResidual_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (i : Site W ℓ) {A : X → BandMatrix W ℓ} {v : X → BandVector W ℓ} {x : X}
    {A' : X →L[ℂ] BandMatrix W ℓ} {v' : X →L[ℂ] BandVector W ℓ}
    (hA : HasFDerivAt A A' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun y ↦ pinnedResidual (A y) i (v y))
      ((bandMatrixMulVecAtCLM (pinnedVector i (v x))).comp A'+
        (bandMatrixMulVecCLM (pinnedResidualJacobianMatrix (A x) i (v x))).comp v') x := by
  let B : BandMatrix W ℓ →L[ℂ] BandVector W ℓ →L[ℂ] BandVector W ℓ :=
    (Matrix.mulVecBilin ℂ ℂ).toContinuousBilinearMap
  let T := bandMatrixMulVecCLM (pinnedTangentMatrix i)
  let e : BandVector W ℓ →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hPin := (hasFDerivAt_pinnedVector_complex i (v x)).comp x hv
  have hEval := e.hasFDerivAt.comp x hv
  have hProd := B.hasFDerivAt_of_bilinear hA hPin
  have hSmul := hEval.smul hPin
  have h := hProd.sub hSmul
  convert h using 1
  · exact rfl
  · apply ContinuousLinearMap.ext
    intro y
    have hJ := pinnedResidualJacobianMatrix_mulVec (A x) i (v x) (v' y)
    change A' y *ᵥ pinnedVector i (v x)+pinnedResidualJacobianMatrix (A x) i (v x) *ᵥ v' y =
      (A x *ᵥ (pinnedTangentMatrix i *ᵥ v' y)+A' y *ᵥ pinnedVector i (v x))-
        ((v x i) • (pinnedTangentMatrix i *ᵥ v' y)+(v' y i) • pinnedVector i (v x))
    rw [hJ]
    abel

end NHBandPoisson
