module

public import NHBandPoisson.OpenKernelGramChart

/-! The fixed-parameter law of arbitrary marks of the free kernel chart,
with the Gaussian constraint and regressed determinant separated. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_volume_freeKernelCoords_ne_zero (i : Site W ℓ) :
    ∀ᵐ x ∂(volume : Measure (DeletedSite i → ℂ)), ∀ r, x r ≠ 0 := by
  rw [volume_pi, ae_all_iff]
  intro r
  rw [ae_iff]
  simpa only [not_ne_iff] using
    Measure.pi_hyperplane (fun _ : DeletedSite i ↦ (volume : Measure ℂ)) r (0 : ℂ)

theorem continuous_openKernelRegressedRows (z : ℂ) (i : Site W ℓ) (x : DeletedSite i → ℂ) :
    Continuous (openKernelRegressedRows z i x) := by
  apply continuous_pi
  intro r
  exact (continuous_gaussianRowAtAction (fixedKernelRowCoefficients i x r)).comp
    (continuous_const.prodMk (continuous_apply r))

private theorem openKernelRegressionWeight_freeMark (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    (H : (DeletedSite i → ℂ) → ℝ≥0∞) (x : DeletedSite i → ℂ) (hx : ∀ r, x r ≠ 0) :
    openKernelRegressionWeight z i (fun p ↦ H p.2) x =
      (openKernelRawActionDensity z i (fixedKernelPinnedVector i x) *
        openKernelMinorWeight z i (fixedKernelPinnedVector i x)) * H x := by
  let Y := OpenKernelRetainedRows i
  let T := OpenKernelActive i → ℂ
  let D (p : T × Y) := ENNReal.ofReal (‖(principalMinor (shiftedBandMatrix
    (assembleOpenKernelRows i (openKernelRegressedRows z i x p.2) p.1) z) i).det‖^2)
  have hD : Measurable D := by
    have hA : Continuous (fun p : T × Y ↦ assembleOpenKernelRows i
        (openKernelRegressedRows z i x p.2) p.1) :=
      (continuous_assembleOpenKernelRows i).comp
        (((continuous_openKernelRegressedRows z i x).comp continuous_snd).prodMk continuous_fst)
    exact ENNReal.measurable_ofReal.comp ((((continuous_shiftedBandMatrix z).comp
      hA).matrix_submatrix Subtype.val Subtype.val).matrix_det.norm.pow 2).measurable
  let ν := Measure.pi (fun r : DeletedSite i ↦ Measure.pi (fun _ : OpenKernelActive r.val ↦ entryLaw W))
  let μ := Measure.pi (fun _ : OpenKernelActive i ↦ entryLaw W)
  have hInner (t : T) : (∫⁻ y, D (t,y) * H x ∂ν) = (∫⁻ y, D (t,y) ∂ν)*H x := by
    have hm : Measurable (fun y : Y ↦ D (t,y)) := by
      change Measurable (D ∘ (fun y : Y ↦ (t,y)))
      exact hD.comp (measurable_const.prodMk measurable_id)
    exact lintegral_mul_const _ hm
  have hOuter : Measurable (fun t : T ↦ ∫⁻ y, D (t,y) ∂ν) := hD.lintegral_prod_right'
  rw [openKernelRegressionWeight_eq_raw hW z i _ x hx]
  change openKernelRawActionDensity z i (fixedKernelPinnedVector i x) *
      (∫⁻ t, ∫⁻ y, D (t,y) * H x ∂ν ∂μ) = _
  simp_rw [hInner]
  rw [lintegral_mul_const _ hOuter, ← mul_assoc]
  unfold openKernelMinorWeight
  congr 2
  exact lintegral_openKernelRetainedMinor_eq_fullResidual z i x hx

/-- Test the actual open kernel chart against any nonnegative Borel mark. -/
theorem lintegral_openPinnedKernel_freeMark {n : ℕ} (hW : 0 < W) (z : ℂ) (a : Fin W)
    {H : (DeletedSite ((Fin.last n,a) : Site W (n+1)) → ℂ) → ℝ≥0∞} (hH : Measurable H) :
    let i : Site W (n+1) := (Fin.last n,a)
    (∫⁻ A, H (pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W (n+1)) =
      ∫⁻ x, (openKernelRawActionDensity z i (fixedKernelPinnedVector i x) *
          openKernelMinorWeight z i (fixedKernelPinnedVector i x)) * H x := by
  let i : Site W (n+1) := (Fin.last n,a)
  change (∫⁻ A, H (pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W (n+1)) = _
  have h := lintegral_openPinnedKernel_regression hW z a (H := fun p ↦ H p.2) (hH.comp measurable_snd)
  change (∫⁻ A, H (pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W (n+1)) =
    ∫⁻ x, openKernelRegressionWeight z i (fun p ↦ H p.2) x at h
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_volume_freeKernelCoords_ne_zero i] with x hx
  exact openKernelRegressionWeight_freeMark hW z i H x hx

end NHBandPoisson
