module

public import NHBandPoisson.JointAffineJacobianSpectral
public import NHBandPoisson.OpenJointGaussianArea

/-! Express the real area Jacobian in supported-entry coordinates
using the characteristic coefficient, principal minor, and pivot action. -/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {n : ℕ}

theorem jointSplitChartEntryEquiv_mem_domain (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) {u : JointSupportedEntry S → ℂ}
    (hu : u∈jointSquareChartNonzeroDomain S hS) :
    jointSplitChartEntryEquiv S hS u∈jointSplitChartNonzeroDomain S := by
  change (jointSplitChartPack S).symm (jointSplitChartPack S (jointChartEntryEquiv S hS u))
    ∈ jointSupportedNonzeroDomain S
  rwa [LinearEquiv.symm_apply_apply]

theorem det_fderiv_jointSquareEigenpairChart_eq_split (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    {u : JointSupportedEntry S → ℂ} (hu : u∈jointSquareChartNonzeroDomain S hS) :
    LinearMap.det (fderiv ℂ (jointSquareEigenpairChart S hS) u).toLinearMap =
      LinearMap.det (fderiv ℂ (jointSplitEigenpairChart S hS) (jointSplitChartEntryEquiv S hS u)).toLinearMap := by
  let e := (jointSplitChartEntryEquiv S hS).toContinuousLinearEquiv
  let C := jointSquareEigenpairChart S hS
  let C' := jointSplitEigenpairChart S hS
  let D := fderiv ℂ C u
  have hd : HasFDerivAt C D (e.symm (e u)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (differentiableAt_jointSquareEigenpairChart S hS hu).hasFDerivAt
  have hC' : HasFDerivAt C' (e.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap)) (e u) :=
    e.toContinuousLinearMap.hasFDerivAt.comp (e u) (hd.comp (e u) e.symm.toContinuousLinearMap.hasFDerivAt)
  change LinearMap.det D.toLinearMap = LinearMap.det (fderiv ℂ C' (e u)).toLinearMap
  rw [hC'.fderiv]
  exact (LinearMap.det_conj D.toLinearMap e.toLinearEquiv).symm

theorem abs_det_fderiv_jointSquareEigenpairChart (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    {u : JointSupportedEntry S → ℂ} (hu : u∈jointSquareChartNonzeroDomain S hS) :
    let x := jointSplitChartEntryEquiv S hS u
    let hx := jointSplitChartEntryEquiv_mem_domain S hS hu
    let Y := jointSplitShiftedMatrix S hS x
    let l := jointChartLine (x.1.1 ∘ Fin.castSucc)
    let r := jointChartLine x.1.2
    let T := jointPathPivotAction l r (jointChartLine_nonzero hx.1) (jointChartLine_nonzero hx.2)
    |(fderiv ℝ (jointSquareEigenpairChart S hS) u).det|=
      ‖Y.charpoly.coeff 1‖^2*‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖^2/
        ‖LinearMap.det T.toLinearMap‖^2 := by
  intro x hx Y l r T
  let C := jointSquareEigenpairChart S hS
  let D := fderiv ℂ C u
  have hDiff : HasFDerivAt C D u := (differentiableAt_jointSquareEigenpairChart S hS hu).hasFDerivAt
  have hReal : fderiv ℝ C u=D.restrictScalars ℝ := (hDiff.restrictScalars ℝ).fderiv
  change |(fderiv ℝ C u).det|=_
  rw [hReal]
  change |LinearMap.det (D.toLinearMap.restrictScalars ℝ)|=_
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  change |Complex.normSq (LinearMap.det D.toLinearMap)|=_
  rw [Complex.normSq_eq_norm_sq,abs_of_nonneg (sq_nonneg _)]
  unfold D C
  rw [det_fderiv_jointSquareEigenpairChart_eq_split S hS hu,
    norm_det_fderiv_jointSplitEigenpairChart_eq_spectral S hS hx,div_pow,mul_pow]

noncomputable def jointSquareSpectralJacobian (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (u : JointSupportedEntry S → ℂ) : ℝ := by
  classical
  exact if hu : u∈jointSquareChartNonzeroDomain S hS then
      let x := jointSplitChartEntryEquiv S hS u
      let hx := jointSplitChartEntryEquiv_mem_domain S hS hu
      let Y := jointSplitShiftedMatrix S hS x
      let l := jointChartLine (x.1.1 ∘ Fin.castSucc)
      let r := jointChartLine x.1.2
      let T := jointPathPivotAction l r (jointChartLine_nonzero hx.1) (jointChartLine_nonzero hx.2)
      ‖Y.charpoly.coeff 1‖^2*‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖^2/
        ‖LinearMap.det T.toLinearMap‖^2
    else 0

theorem lintegral_openJointGaussianBranch_spectralJacobian {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (j : JointSpectralLabel (OpenJointScalarCount W L))
    (F : (JointSupportedEntry (openJointScalarSupport hW hL) → ℂ) ×
      (JointSupportedEntry (openJointScalarSupport hW hL) → ℂ) → ℝ≥0∞)
    (hF : Measurable F) :
    let S := openJointScalarSupport hW hL
    let hS := openJointScalarSupport_pivots hW hL
    let C := jointSquareEigenpairChart S hS
    (∫⁻ x, F (openJointScalarEntries hW hL x,jointSquareBranchInverse S j (openJointScalarEntries hW hL x))
      ∂openSampleLaw W L) =
      ∫⁻ u in jointSquareSpectralBranch S hS j,
        ENNReal.ofReal (jointSquareSpectralJacobian S hS u)*
          (jointGaussianEntriesDensity W S (C u)*F (C u,u)) := by
  intro S hS C
  rw [lintegral_openJointGaussianBranch hW hL j F hF]
  apply setLIntegral_congr_fun (measurableSet_jointSquareSpectralBranch S hS j)
  intro u hu
  have hU : u∈jointSquareChartNonzeroDomain S hS := hu.1
  change ENNReal.ofReal |(fderiv ℝ C u).det| *(jointGaussianEntriesDensity W S (C u)*F (C u,u))=
    ENNReal.ofReal (jointSquareSpectralJacobian S hS u)*(jointGaussianEntriesDensity W S (C u)*F (C u,u))
  apply congrArg (fun y : ℝ ↦ ENNReal.ofReal y*(jointGaussianEntriesDensity W S (C u)*F (C u,u)))
  rw [abs_det_fderiv_jointSquareEigenpairChart S hS hU]
  unfold jointSquareSpectralJacobian
  rw [dite_eq_left hU]

end NHBandPoisson
