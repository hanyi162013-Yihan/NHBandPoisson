module

public import NHBandPoisson.GrowingDensityOpenKernelChart
public import NHBandPoisson.OpenKernelProjectiveLaw

/-! The arbitrary-pin law under the original Gaussian rows and under
isotropic projective Gaussian volume. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

theorem lintegral_growingDensityOpenPinnedKernel_chartDensity (hW : 0 < W) (z : ℂ) (i : Site W n)
    {H : BandMatrix W n × (DeletedSite i → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ A, H (A,pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W n) =
      ∫⁻ x, ∫⁻ b, openKernelChartWeight z i b x * H (openKernelMatrixAtChart z i b x,x)
        ∂Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W) := by
  let P := (OpenKernelOtherEntry i → ℂ) × (DeletedSite i → ℂ)
  let ν := Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W)
  let G (p : P) := openKernelChartWeight z i p.1 p.2 * H (openKernelMatrixAtChart z i p.1 p.2,p.2)
  have hG : Measurable G := (measurable_openKernelChartWeight z i).mul
    (hH.comp ((measurable_openKernelMatrixAtChart z i).prodMk measurable_snd))
  refine (lintegral_growingDensityOpenPinnedKernel_chart hW z i hH).trans ?_
  simp_rw [← mul_assoc]
  change (∫⁻ b, (∫⁻ x in fixedKernelChartDomain (assembleOpenKernelOther i b) z i,
    G (b,x)) ∂ν) = _
  have hEq (b : OpenKernelOtherEntry i → ℂ) :
      (∫⁻ x in fixedKernelChartDomain (assembleOpenKernelOther i b) z i, G (b,x)) =
        ∫⁻ x, G (b,x) := by
    let S := fixedKernelChartDomain (assembleOpenKernelOther i b) z i
    rw [← lintegral_indicator (measurableSet_fixedKernelChartDomain _ z i)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      dsimp only [G]
      rw [openKernelChartWeight_eq_zero_of_not_mem _ _ _ _ hx, zero_mul]
  simp_rw [hEq]
  exact lintegral_lintegral_swap (f := fun b x ↦ G (b,x)) hG.aemeasurable

theorem lintegral_growingDensityOpenPinnedKernel_regression (hW : 0 < W) (z : ℂ) (i : Site W n)
    {H : BandMatrix W n × (DeletedSite i → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ A, H (A,pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W n) =
      ∫⁻ x, openKernelRegressionWeight z i H x := by
  refine (lintegral_growingDensityOpenPinnedKernel_chartDensity hW z i hH).trans (lintegral_congr ?_)
  intro x
  exact openKernel_chartWeight_lintegral_eq_regression hW z i hH x

private theorem growingDensityOpenKernelRegressionWeight_freeMark (hW : 0 < W) (z : ℂ) (i : Site W n)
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
theorem lintegral_growingDensityOpenPinnedKernel_freeMark (hW : 0 < W) (z : ℂ) (i : Site W n)
    {H : (DeletedSite i → ℂ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A, H (pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W n) =
      ∫⁻ x, (openKernelRawActionDensity z i (fixedKernelPinnedVector i x) *
          openKernelMinorWeight z i (fixedKernelPinnedVector i x)) * H x := by
  have h := lintegral_growingDensityOpenPinnedKernel_regression hW z i (H := fun p ↦ H p.2) (hH.comp measurable_snd)
  change (∫⁻ A, H (pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W n) =
    ∫⁻ x, openKernelRegressionWeight z i (fun p ↦ H p.2) x at h
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_volume_freeKernelCoords_ne_zero i] with x hx
  exact growingDensityOpenKernelRegressionWeight_freeMark hW z i H x hx

theorem lintegral_growingDensityOpenPinnedKernel_projectiveVolumeFreeMark (hW : 0 < W) (z : ℂ) (i : Site W n)
    {H : (DeletedSite i → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W n) =
      ∫⁻ v, openKernelProjectiveWeight z i v * H (gaussianProjectiveCoordinate i v)
        ∂Measure.pi (fun _ : Site W n ↦ circularGaussian (1/2)) := by
  let P (x : DeletedSite i → ℂ) := openKernelProjectiveWeight z i (fixedKernelPinnedVector i x) * H x
  have hP : Measurable P :=
    ((measurable_openKernelProjectiveWeight z i).comp (measurable_fixedKernelPinnedVector i)).mul hH
  let ν := Measure.pi (fun _ : Site W n ↦ circularGaussian (1/2))
  have hGauss :
      (∫⁻ v, openKernelProjectiveWeight z i v * H (gaussianProjectiveCoordinate i v) ∂ν) =
        ∫⁻ v, P (gaussianProjectiveCoordinate i v) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I := Site W n)] with v hv
    unfold P
    rw [fixedKernelPinnedVector_gaussianProjectiveCoordinate i v (hv i),
      openKernelProjectiveWeight_smul hW z i (inv_ne_zero (hv i)) v
        (fun r ↦ ⟨openKernelDiagonalLabel r.val,hv r.val⟩)]
  have hc := lintegral_gaussianProjectiveCoordinate i hP
  let C := gaussianProjectiveChartConstant (Fintype.card (DeletedSite i))
  change C * (∫⁻ A, H (pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W n) = _
  rw [hGauss,hc,lintegral_growingDensityOpenPinnedKernel_freeMark hW z i hH]
  apply congrArg (fun t : ℝ≥0∞ ↦ C*t)
  apply lintegral_congr_ae
  filter_upwards [ae_volume_freeKernelCoords_ne_zero i] with x hx
  let aD := 1 + ∑ j : DeletedSite i, ‖x j‖^2
  let k := Fintype.card (DeletedSite i)+1
  have hD : 0 < aD := by dsimp only [aD]; positivity
  have he : ENNReal.ofReal (aD⁻¹^k) * ENNReal.ofReal (aD^k) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hD.le) _), ← mul_pow,
      inv_mul_cancel₀ hD.ne',one_pow,ENNReal.ofReal_one]
  unfold P
  rw [openKernelProjectiveWeight_eq_pinnedMinor z i x hx]
  change _ = ENNReal.ofReal (aD⁻¹^k) * ((ENNReal.ofReal (aD^k) * _) * _)
  rw [← mul_assoc, ← mul_assoc, he, one_mul]

/-- A scale-invariant observable of the actual open kernel sees a
homogeneous density under the full isotropic Gaussian reference. -/
theorem lintegral_growingDensityOpenPinnedKernel_projectiveMark (hW : 0 < W) (z : ℂ) (i : Site W n)
    {H : BandVector W n → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v) :
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)) ∂openMatrixLaw W n) =
      ∫⁻ v, openKernelProjectiveWeight z i v * H v
        ∂Measure.pi (fun _ : Site W n ↦ circularGaussian (1/2)) := by
  have h := lintegral_growingDensityOpenPinnedKernel_projectiveVolumeFreeMark hW z i
    (H := fun x ↦ H (fixedKernelPinnedVector i x)) (hH.comp (measurable_fixedKernelPinnedVector i))
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I := Site W n)] with v hv
  rw [fixedKernelPinnedVector_gaussianProjectiveCoordinate i v (hv i), hScale _ (inv_ne_zero (hv i))]

end NHBandPoisson
