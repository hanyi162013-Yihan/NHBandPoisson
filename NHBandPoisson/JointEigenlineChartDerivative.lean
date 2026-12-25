module

public import NHBandPoisson.JointEigenlineJacobianBlocks
public import NHBandPoisson.LinearMapBlockTriangular
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-! Differentiate the two eigenline equations in fixed affine tangent
frames. The left line is represented by a row covector. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

private theorem hasFDerivAt_affine_constraint {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a b : F) (L N : E →L[ℂ] F) (z : E →L[ℂ] ℂ) :
    HasFDerivAt (fun x ↦ a+L x-z x • (b+N x)) (L-z.smulRight b) 0 := by
  have hL := L.hasFDerivAt.const_add a (x := 0)
  have hN := N.hasFDerivAt.const_add b (x := 0)
  have hZ := z.hasFDerivAt (x := 0)
  have h := hL.sub (hZ.smul hN)
  change HasFDerivAt ((fun x ↦ a+L x)-(z : E→ℂ) • fun x ↦ b+N x) _ _
  simpa only [Pi.smul_apply,map_zero,add_zero,zero_smul,zero_add] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev JointRightTangentCoordinates (ι : Type*) := (ι ⊕ Unit) → ℂ

abbrev JointLeftTangentCoordinates (ι : Type*) := ι → ℂ

abbrev JointTangentCoordinates (ι : Type*) := JointLeftTangentCoordinates ι × JointRightTangentCoordinates ι

def jointRightTangentMask : JointRightTangentCoordinates ι →ₗ[ℂ] JointRightTangentCoordinates ι where
  toFun x := Sum.elim (fun i ↦ x (.inl i)) (fun _ ↦ 0)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' c x := by ext i; cases i <;> simp

def jointBaseColumn (U : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) : JointRightTangentCoordinates ι :=
  fun i ↦ U i (.inr ())

def jointBaseCovectorRow (A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) : JointLeftTangentCoordinates ι :=
  fun i ↦ A (.inr ()) (.inl i)

def jointCovectorTangent (A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) :
    JointLeftTangentCoordinates ι →ₗ[ℂ] JointLeftTangentCoordinates ι :=
  ((A.submatrix Sum.inl Sum.inl)ᵀ).mulVecLin

def jointChartSpectral : JointRightTangentCoordinates ι →ₗ[ℂ] ℂ :=
  LinearMap.proj (.inr ())

def jointEigenlineLocalResidual (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (p : JointTangentCoordinates ι) : JointTangentCoordinates ι :=
  let z := jointChartSpectral p.2
  let L := Vᴴ*Y*U
  let G := Vᴴ*U
  let δR := U*ᵥjointRightTangentMask p.2
  (jointBaseCovectorRow L+jointCovectorTangent L p.1-
      z • (jointBaseCovectorRow G+jointCovectorTangent G p.1),
    Y*ᵥjointBaseColumn U+Y*ᵥδR-z • (jointBaseColumn U+δR))

noncomputable def jointEigenlineLocalDerivative (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) :
    JointTangentCoordinates ι →ₗ[ℂ] JointTangentCoordinates ι :=
  blockUpperLinearMap
    (jointCovectorTangent (Vᴴ*Y*U))
    (-(jointChartSpectral.smulRight (jointBaseCovectorRow (Vᴴ*U))))
    (jointRightConstraintBlock Y U).mulVecLin

private theorem mulVec_jointRightConstraintBlock (Y U : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (p : JointRightTangentCoordinates ι) :
    (jointRightConstraintBlock Y U)*ᵥp =
      Y*ᵥ(U*ᵥjointRightTangentMask p)-jointChartSpectral p • jointBaseColumn U := by
  funext i
  rw [Matrix.mulVec_mulVec]
  show (∑ j, (jointRightConstraintBlock Y U) i j*p j)=
      (∑ j, (Y*U) i j*jointRightTangentMask p j)-p (.inr ())*U i (.inr ())
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [jointRightConstraintBlock,Matrix.of_apply,jointRightTangentMask]
  <;> ring

theorem hasFDerivAt_jointEigenlineLocalResidual (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) :
    HasFDerivAt (jointEigenlineLocalResidual Y U V)
      (LinearMap.toContinuousLinearMap (jointEigenlineLocalDerivative Y U V)) 0 := by
  let E := JointLeftTangentCoordinates ι
  let F := JointRightTangentCoordinates ι
  let L := Vᴴ*Y*U
  let G := Vᴴ*U
  let f := ContinuousLinearMap.fst ℂ E F
  let g := ContinuousLinearMap.snd ℂ E F
  let z := (LinearMap.toContinuousLinearMap (jointChartSpectral (ι := ι))).comp g
  let P := LinearMap.toContinuousLinearMap (U.mulVecLin.comp jointRightTangentMask)
  let B := LinearMap.toContinuousLinearMap Y.mulVecLin
  have hLeft := hasFDerivAt_affine_constraint (jointBaseCovectorRow L) (jointBaseCovectorRow G)
    ((LinearMap.toContinuousLinearMap (jointCovectorTangent L)).comp f)
    ((LinearMap.toContinuousLinearMap (jointCovectorTangent G)).comp f) z
  have hRight := hasFDerivAt_affine_constraint (Y*ᵥjointBaseColumn U) (jointBaseColumn U)
    (B.comp (P.comp g)) (P.comp g) z
  have h := hLeft.prodMk hRight
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · rfl
  · exact (mulVec_jointRightConstraintBlock Y U p.2).symm

theorem abs_det_jointEigenlineLocalDerivative (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (hV : Vᴴ*V=1) (hLeft : ∀ j : ι, (Vᴴ*Y*U) (.inr ()) (.inl j)=0) :
    |LinearMap.det ((jointEigenlineLocalDerivative Y U V).restrictScalars ℝ)|=
      ‖jointFrameOverlap U V‖^2*‖(jointReducedMatrix Y U V).det‖^4 := by
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  change |Complex.normSq (LinearMap.det (jointEigenlineLocalDerivative Y U V))|=_
  rw [abs_of_nonneg (Complex.normSq_nonneg _),← Complex.sq_norm,
    jointEigenlineLocalDerivative,det_blockUpperLinearMap]
  have hB : LinearMap.det (jointCovectorTangent (Vᴴ*Y*U))=(jointReducedMatrix Y U V).det := by
    change LinearMap.det (((jointReducedMatrix Y U V)ᵀ).toLin')=_
    rw [LinearMap.det_toLin',Matrix.det_transpose]
  rw [hB,show LinearMap.det (jointRightConstraintBlock Y U).mulVecLin=
    (jointRightConstraintBlock Y U).det from LinearMap.det_toLin' _,
    norm_mul,mul_pow,norm_det_jointRightConstraintBlock Y U V hV hLeft]
  ring

end NHBandPoisson
