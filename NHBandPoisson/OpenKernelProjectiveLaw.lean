module

public import NHBandPoisson.OpenKernelMassChartLaw
public import NHBandPoisson.GaussianProjectiveChart

/-! The actual open kernel line relative to isotropic Gaussian projective volume. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurable_fixedKernelPinnedVector (i : Site W ℓ) :
    Measurable (fixedKernelPinnedVector i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j=i
  · subst j
    simpa only [fixedKernelPinnedVector_pin] using (measurable_const (a := (1 : ℂ)))
  · change Measurable (fun x ↦ fixedKernelPinnedVector i x (⟨j,h⟩ : DeletedSite i).val)
    have he : (fun x : DeletedSite i → ℂ ↦ fixedKernelPinnedVector i x (⟨j,h⟩ : DeletedSite i).val) =
        fun x ↦ x ⟨j,h⟩ := funext fun x ↦ fixedKernelPinnedVector_retained i x ⟨j,h⟩
    rw [he]
    exact measurable_pi_apply _

theorem fixedKernelPinnedVector_gaussianProjectiveCoordinate (i : Site W ℓ)
    (v : BandVector W ℓ) (hi : v i ≠ 0) :
    fixedKernelPinnedVector i (gaussianProjectiveCoordinate i v) = (v i)⁻¹ • v := by
  funext j
  by_cases h : j=i
  · subst j
    rw [fixedKernelPinnedVector_pin]
    change 1 = (v i)⁻¹ * v i
    rw [inv_mul_cancel₀ hi]
  · change fixedKernelPinnedVector i (gaussianProjectiveCoordinate i v) (⟨j,h⟩ : DeletedSite i).val =
      (v i)⁻¹ * v j
    rw [fixedKernelPinnedVector_retained, gaussianProjectiveCoordinate, div_eq_mul_inv,mul_comm]

theorem ae_gaussianProjectiveAmbient_coords_ne_zero {I : Type*} [Fintype I] :
    ∀ᵐ v ∂Measure.pi (fun _ : I ↦ circularGaussian (1/2)), ∀ j, v j ≠ 0 := by
  let : NullSingletonClass (circularGaussian (1/2)) := by
    rw [circularGaussian_eq_withDensity (by norm_num : (1/2 : ℝ≥0) ≠ 0)]
    infer_instance
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  simpa only [not_ne_iff] using Measure.pi_hyperplane (fun _ : I ↦ circularGaussian (1/2)) j (0 : ℂ)

/-- The fixed-parameter kernel tested against an arbitrary chart mark has
an equivalent density with respect to Gaussian projective volume. -/
theorem lintegral_openPinnedKernel_projectiveVolumeFreeMark {n : ℕ} (hW : 0 < W)
    (z : ℂ) (a : Fin W)
    {H : (DeletedSite ((Fin.last n,a) : Site W (n+1)) → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    let i : Site W (n+1) := (Fin.last n,a)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W (n+1)) =
      ∫⁻ v, openKernelProjectiveWeight z i v * H (gaussianProjectiveCoordinate i v)
        ∂Measure.pi (fun _ : Site W (n+1) ↦ circularGaussian (1/2)) := by
  let i : Site W (n+1) := (Fin.last n,a)
  let P (x : DeletedSite i → ℂ) := openKernelProjectiveWeight z i (fixedKernelPinnedVector i x) * H x
  have hP : Measurable P :=
    ((measurable_openKernelProjectiveWeight z i).comp (measurable_fixedKernelPinnedVector i)).mul hH
  let ν := Measure.pi (fun _ : Site W (n+1) ↦ circularGaussian (1/2))
  have hGauss :
      (∫⁻ v, openKernelProjectiveWeight z i v * H (gaussianProjectiveCoordinate i v) ∂ν) =
        ∫⁻ v, P (gaussianProjectiveCoordinate i v) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I := Site W (n+1))] with v hv
    unfold P
    rw [fixedKernelPinnedVector_gaussianProjectiveCoordinate i v (hv i),
      openKernelProjectiveWeight_smul hW z i (inv_ne_zero (hv i)) v
        (fun r ↦ ⟨openKernelDiagonalLabel r.val,hv r.val⟩)]
  have hc := lintegral_gaussianProjectiveCoordinate i hP
  let C := gaussianProjectiveChartConstant (Fintype.card (DeletedSite i))
  change C * (∫⁻ A, H (pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W (n+1)) = _
  rw [hGauss,hc,lintegral_openPinnedKernel_freeMark hW z a hH]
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
theorem lintegral_openPinnedKernel_projectiveMark {n : ℕ} (hW : 0 < W) (z : ℂ) (a : Fin W)
    {H : BandVector W (n+1) → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v) :
    let i : Site W (n+1) := (Fin.last n,a)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)) ∂openMatrixLaw W (n+1)) =
      ∫⁻ v, openKernelProjectiveWeight z i v * H v
        ∂Measure.pi (fun _ : Site W (n+1) ↦ circularGaussian (1/2)) := by
  let i : Site W (n+1) := (Fin.last n,a)
  have h := lintegral_openPinnedKernel_projectiveVolumeFreeMark hW z a
    (H := fun x ↦ H (fixedKernelPinnedVector i x)) (hH.comp (measurable_fixedKernelPinnedVector i))
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I := Site W (n+1))] with v hv
  rw [fixedKernelPinnedVector_gaussianProjectiveCoordinate i v (hv i), hScale _ (inv_ne_zero (hv i))]

end NHBandPoisson
