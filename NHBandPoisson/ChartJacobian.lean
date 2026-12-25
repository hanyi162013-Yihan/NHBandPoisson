module

public import NHBandPoisson.ProjectiveChart
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-! Differentiate the solved diagonal equations to compare the chart
Jacobian with the eigenpair residual Jacobian. -/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem isOpen_pinnedDomain (i : Site W ℓ) : IsOpen (pinnedDomain i) := by
  have heq : pinnedDomain i = ⋂ j : Site W ℓ, {x | pinnedVector i x j ≠ 0} := by
    ext x
    simp [pinnedDomain]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro j
  exact (isClosed_eq ((continuous_apply j).comp (continuous_pinnedVector i))
    continuous_const).isOpen_compl

/-- The eigenpair residual for a fixed matrix, in the same pinned chart. -/
def pinnedResidual (A : BandMatrix W ℓ) (i : Site W ℓ) (x : BandVector W ℓ) :
    BandVector W ℓ :=
  fun j ↦ (A *ᵥ pinnedVector i x) j - x i * pinnedVector i x j

@[fun_prop] private theorem differentiable_pinnedVector_coord (i j : Site W ℓ) :
    Differentiable ℝ (fun x : BandVector W ℓ ↦ pinnedVector i x j) := by
  by_cases h : j = i
  · simp only [pinnedVector, ite_eq_left h]
    exact differentiable_const _
  · simp only [pinnedVector, ite_eq_right h]
    fun_prop

theorem differentiable_pinnedResidual (A : BandMatrix W ℓ) (i : Site W ℓ) :
    Differentiable ℝ (pinnedResidual A i) := by
  intro x
  apply differentiableAt_pi.2
  intro j
  change DifferentiableAt ℝ (fun y : BandVector W ℓ ↦
    (∑ k, A j k * pinnedVector i y k) - y i * pinnedVector i y j) x
  fun_prop

private theorem pinnedResidual_shift (O : BandMatrix W ℓ) (i : Site W ℓ)
    (x : BandVector W ℓ) {y : BandVector W ℓ} (hy : y ∈ pinnedDomain i) (j : Site W ℓ) :
    pinnedResidual (pinnedMatrix O i x) i y j +
      (pinnedDiagonal O i y j - pinnedDiagonal O i x j) * pinnedVector i y j = 0 := by
  have he := congrFun (pinnedMatrix_rightEigenpair O i hy) j
  simp only [pinnedMatrix, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul] at he
  simp only [pinnedResidual, pinnedMatrix, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  linear_combination he

/-- Multiplying the diagonal Jacobian by the pinned vector recovers the
negative eigenpair residual Jacobian, component by component. -/
theorem pinnedDiagonal_fderiv_mul (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i) (h : BandVector W ℓ) (j : Site W ℓ) :
    (fderiv ℝ (pinnedDiagonal O i) x h) j * pinnedVector i x j =
      -(fderiv ℝ (pinnedResidual (pinnedMatrix O i x) i) x h) j := by
  let π : BandVector W ℓ →L[ℝ] ℂ := ContinuousLinearMap.proj j
  let T := pinnedDiagonal O i
  let E := pinnedResidual (pinnedMatrix O i x) i
  let a (y : BandVector W ℓ) := T y j
  let b (y : BandVector W ℓ) := pinnedVector i y j
  let f (y : BandVector W ℓ) := E y j
  let T' := π.comp (fderiv ℝ T x)
  let E' := π.comp (fderiv ℝ E x)
  have hT : HasFDerivAt a T' x :=
    π.hasFDerivAt.comp x (differentiableAt_pinnedDiagonal O i hx).hasFDerivAt
  have hE : HasFDerivAt f E' x :=
    π.hasFDerivAt.comp x ((differentiable_pinnedResidual _ i) x).hasFDerivAt
  have hB : HasFDerivAt b (fderiv ℝ b x) x :=
    ((differentiable_pinnedVector_coord i j) x).hasFDerivAt
  have hprod : HasFDerivAt (fun y ↦ (a y - a x) * b y) (b x • T') x := by
    have hp := (hT.sub_const (a x)).fun_mul hB
    have hzero : (0 : ℂ) • fderiv ℝ b x = 0 := by
      ext h
      simp
    simpa only [sub_self, hzero, zero_add] using hp
  have hsum : HasFDerivAt (fun y ↦ f y + (a y - a x) * b y) (E' + b x • T') x :=
    hE.fun_add hprod
  have hz : (fun _ : BandVector W ℓ ↦ (0 : ℂ)) =ᶠ[𝓝 x]
      fun y ↦ f y + (a y - a x) * b y :=
    by
      have hm : ∀ᶠ y in 𝓝 x, y ∈ pinnedDomain i := (isOpen_pinnedDomain i).mem_nhds hx
      exact hm.mono fun y hy ↦ (pinnedResidual_shift O i x hy j).symm
  have hh := (hsum.congr_of_eventuallyEq hz).unique (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x)
  have heq := congrArg (fun L : BandVector W ℓ →L[ℝ] ℂ ↦ L h) hh
  change (fderiv ℝ E x h) j + b x * (fderiv ℝ T x h) j = 0 at heq
  change (fderiv ℝ T x h) j * b x = -(fderiv ℝ E x h) j
  linear_combination heq

noncomputable def coordinateScaleReal (v : BandVector W ℓ) :
    BandVector W ℓ →L[ℝ] BandVector W ℓ :=
  ((Matrix.diagonal v).mulVecLin.toContinuousLinearMap).restrictScalars ℝ

theorem det_coordinateScaleReal (v : BandVector W ℓ) :
    (coordinateScaleReal v).det = ∏ j, ‖v j‖ ^ 2 := by
  change LinearMap.det (((Matrix.diagonal v).toLin').restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Matrix.det_diagonal,
    Algebra.norm_complex_eq, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  change Complex.normSq (v j) = ‖v j‖ ^ 2
  exact Complex.normSq_eq_norm_sq _

/-- The projective diagonal Jacobian equals the residual Jacobian divided by
the product of the squared moduli of the pinned coordinates. -/
theorem pinnedDiagonal_abs_det_fderiv (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i) :
    |(fderiv ℝ (pinnedDiagonal O i) x).det| =
      |(fderiv ℝ (pinnedResidual (pinnedMatrix O i x) i) x).det| /
        (∏ j, ‖pinnedVector i x j‖ ^ 2) := by
  let v := pinnedVector i x
  let M := coordinateScaleReal v
  let T := fderiv ℝ (pinnedDiagonal O i) x
  let E := fderiv ℝ (pinnedResidual (pinnedMatrix O i x) i) x
  have hJM : M.comp T = -E := by
    ext h j
    change ((Matrix.diagonal v) *ᵥ T h) j = -(E h j)
    rw [Matrix.mulVec_diagonal, mul_comm]
    exact pinnedDiagonal_fderiv_mul O i hx h j
  have hdet := congrArg ContinuousLinearMap.det hJM
  change LinearMap.det (M.toLinearMap.comp T.toLinearMap) =
    LinearMap.det (-E.toLinearMap) at hdet
  rw [LinearMap.det_comp, ← neg_one_smul ℝ E.toLinearMap, LinearMap.det_smul] at hdet
  have habs := congrArg abs hdet
  have hv : 0 < ∏ j, ‖v j‖ ^ 2 :=
    Finset.prod_pos fun j _ ↦ sq_pos_of_pos (norm_pos_iff.2 (hx j))
  change |T.det| = |E.det| / (∏ j, ‖v j‖ ^ 2)
  apply (eq_div_iff hv.ne').2
  rw [mul_comm]
  change |M.det * T.det| = _ at habs
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
  rw [show M.det = _ from det_coordinateScaleReal v, abs_of_pos hv] at habs
  exact habs

end NHBandPoisson
