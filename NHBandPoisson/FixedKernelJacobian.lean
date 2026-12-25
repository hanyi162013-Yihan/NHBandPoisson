module

public import NHBandPoisson.FixedKernelChart
public import NHBandPoisson.ChartJacobian
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The Jacobian of the solved diagonals at fixed spectral parameter. -/

@[expose] public section

open Filter
open scoped Matrix BigOperators Topology

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem differentiableAt_fixedKernelDiagonal (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (hx : ∀ j, x j ≠ 0) :
    DifferentiableAt ℂ (fixedKernelDiagonal O z i) x := by
  let V := DeletedSite i → ℂ
  let L : V →L[ℂ] V := (principalMinor O i).mulVecLin.toContinuousLinearMap
  apply differentiableAt_pi.2
  intro j
  let e : V →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hLinear : DifferentiableAt ℂ (fun y : V ↦ (principalMinor O i *ᵥ y) j) x :=
    (e.comp L).differentiableAt
  have hn : DifferentiableAt ℂ (fun y : V ↦ (principalMinor O i *ᵥ y) j + fixedKernelColumn O i j) x :=
    hLinear.add (differentiableAt_const _)
  change DifferentiableAt ℂ (fun y : V ↦ z -
    ((principalMinor O i *ᵥ y) j + fixedKernelColumn O i j) / y j) x
  have hj : DifferentiableAt ℂ (fun y : V ↦ y j) x := e.differentiableAt
  have hi : DifferentiableAt ℂ (fun y : V ↦ (y j)⁻¹) x :=
    (differentiableAt_inv (hx j)).comp x hj
  have hh := (differentiableAt_const z).sub (hn.mul hi)
  convert hh using 1
  funext y
  exact congrArg (fun u : ℂ ↦ z-u) (div_eq_mul_inv _ _)

theorem isOpen_fixedKernelNonzeroCoordinates (i : Site W ℓ) :
    IsOpen {x : DeletedSite i → ℂ | ∀ j, x j ≠ 0} := by
  rw [show {x : DeletedSite i → ℂ | ∀ j, x j ≠ 0} =
    ⋂ j : DeletedSite i, {x : DeletedSite i → ℂ | x j ≠ 0} by ext x; simp]
  exact isOpen_iInter_of_finite fun j ↦
    (isClosed_eq (continuous_apply j) continuous_const).isOpen_compl

/-- The complex differential, displayed as a diagonal multiple of the
retained shifted matrix. -/
noncomputable def fixedKernelJacobianMatrix (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) : Matrix (DeletedSite i) (DeletedSite i) ℂ :=
  Matrix.diagonal (fun j ↦ -(x j)⁻¹) * fixedKernelMinor O z i (fixedKernelDiagonal O z i x)

private theorem fixedKernel_fderiv_coordinate (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (hx : ∀ j, x j ≠ 0) (h : DeletedSite i → ℂ) (j : DeletedSite i) :
    (fderiv ℂ (fixedKernelDiagonal O z i) x h) j * x j =
      -(fixedKernelMinor O z i (fixedKernelDiagonal O z i x) *ᵥ h) j := by
  let V := DeletedSite i → ℂ
  let T := fixedKernelDiagonal O z i
  let B := fixedKernelMinor O z i (T x)
  let L : V →L[ℂ] V := B.mulVecLin.toContinuousLinearMap
  let e : V →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let E (y : V) := (B *ᵥ y) j + fixedKernelColumn O i j
  let T' := e.comp (fderiv ℂ T x)
  let E' := e.comp L
  have hT : HasFDerivAt (fun y : V ↦ T y j) T' x :=
    e.hasFDerivAt.comp x (differentiableAt_fixedKernelDiagonal O z i x hx).hasFDerivAt
  have hE : HasFDerivAt E E' x := E'.hasFDerivAt.add_const _
  have hProd : HasFDerivAt (fun y : V ↦ (T y j - T x j) * y j) (x j • T') x := by
    have hp := (hT.sub_const (T x j)).fun_mul e.hasFDerivAt
    have hz : (0 : ℂ) • e = 0 := by
      ext y
      simp
    have he (y : V) : e y = y j := rfl
    simpa only [sub_self, hz, zero_add, he] using hp
  have hsum : HasFDerivAt (fun y : V ↦ E y + (T y j - T x j) * y j) (E' + x j • T') x :=
    hE.fun_add hProd
  have hLocal : ∀ᶠ y in 𝓝 x, ∀ j, y j ≠ 0 :=
    (isOpen_fixedKernelNonzeroCoordinates i).mem_nhds hx
  have hEq : (fun _ : V ↦ (0 : ℂ)) =ᶠ[𝓝 x] fun y ↦ E y + (T y j - T x j) * y j := by
    filter_upwards [hLocal] with y hy
    have hp := congrFun (fixedKernelMinor_mulVec_fixedKernelDiagonal O z i y hy) j
    simp only [fixedKernelMinor, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.neg_apply] at hp
    dsimp only [E]
    have hB : (B *ᵥ y) j = (principalMinor O i *ᵥ y) j + (T x j-z)*y j := by
      simp only [B, fixedKernelMinor, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    rw [hB]
    change (principalMinor O i *ᵥ y) j + (T y j-z)*y j = -fixedKernelColumn O i j at hp
    linear_combination -hp
  have hzero := (hsum.congr_of_eventuallyEq hEq).unique (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) x)
  have hp := congrArg (fun A : V →L[ℂ] ℂ ↦ A h) hzero
  change (B *ᵥ h) j + x j * (fderiv ℂ T x h) j = 0 at hp
  change (fderiv ℂ T x h) j * x j = -(B *ᵥ h) j
  linear_combination hp

theorem hasFDerivAt_fixedKernelDiagonal_complex (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (hx : ∀ j, x j ≠ 0) :
    HasFDerivAt (fixedKernelDiagonal O z i) (fixedKernelJacobianMatrix O z i x).mulVecLin.toContinuousLinearMap x := by
  have hd := (differentiableAt_fixedKernelDiagonal O z i x hx).hasFDerivAt
  have he : fderiv ℂ (fixedKernelDiagonal O z i) x =
      (fixedKernelJacobianMatrix O z i x).mulVecLin.toContinuousLinearMap := by
    ext h j
    change (fderiv ℂ (fixedKernelDiagonal O z i) x h) j = (fixedKernelJacobianMatrix O z i x *ᵥ h) j
    rw [fixedKernelJacobianMatrix, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    have hi := fixedKernel_fderiv_coordinate O z i x hx h j
    field_simp [hx j]
    linear_combination hi
  rwa [he] at hd

/-- The real area factor for the fixed spectral parameter chart. -/
theorem fixedKernelDiagonal_abs_det_fderiv (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (hx : ∀ j, x j ≠ 0) :
    |(fderiv ℝ (fixedKernelDiagonal O z i) x).det| =
      ‖(fixedKernelMinor O z i (fixedKernelDiagonal O z i x)).det‖ ^ 2 / (∏ j, ‖x j‖ ^ 2) := by
  let J := fixedKernelJacobianMatrix O z i x
  have hd := (hasFDerivAt_fixedKernelDiagonal_complex O z i x hx).restrictScalars ℝ
  rw [hd.fderiv]
  change |LinearMap.det (J.toLin'.restrictScalars ℝ)| = _
  rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_eq]
  change |Complex.normSq J.det| = _
  rw [Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
  unfold J fixedKernelJacobianMatrix
  rw [Matrix.det_mul, Matrix.det_diagonal, norm_mul, mul_pow, norm_prod]
  simp only [norm_neg, norm_inv, Finset.prod_inv_distrib, inv_pow, ← Finset.prod_pow]
  rw [div_eq_mul_inv, mul_comm]

end NHBandPoisson
