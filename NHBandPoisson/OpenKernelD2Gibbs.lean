module

public import NHBandPoisson.OpenKernelD2Prefactor

/-! Substitute the exact (D.2) table sum into the actual open-kernel law. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {k n : ℕ}

theorem measurable_alignedPathNormalizedCofactorMixture_angle (k : ℕ) (z : ℂ) (y : Fin n → ℝ) :
    Measurable (alignedPathNormalizedCofactorMixture k z y) := by
  unfold alignedPathNormalizedCofactorMixture
  exact (ENNReal.measurable_ofReal.mul measurable_const).add
    ((measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id))).mul
      measurable_const)

theorem continuous_kernelReferencePrefactor_angle (hk : 0 < k) (z : ℂ) (y : Fin n → ℝ) :
    Continuous (kernelReferencePrefactor k hk z y) := by
  unfold kernelReferencePrefactor kernelReferenceTerminalMixture
  exact continuous_const.mul ((continuous_id.mul continuous_const).add
    ((continuous_const.sub continuous_id).mul continuous_const))

theorem alignedPathNormalizedThetaGibbs_eq_D2 (hk : 0 < k) (z : ℂ) (y : Fin n → ℝ) :
    (normalizedPathGammaConstant k n * ENNReal.ofReal (normalizedPathMassFactor y)) *
       (∫⁻ θ, alignedPathAngleFactor k z y θ * alignedPathNormalizedCofactorMixture k z y θ
         ∂kernelThetaLaw k) =
      (normalizedPathGammaConstant k n * ENNReal.ofReal (kernelReferenceConstant (k+1) n (‖z‖^2))) *
       (∫⁻ θ, alignedPathAngleFactor k z y θ * ENNReal.ofReal (kernelReferencePrefactor k hk z y θ)
         ∂kernelThetaLaw k) := by
  let m := ENNReal.ofReal (normalizedPathMassFactor y)
  let Γ := normalizedPathGammaConstant k n
  let C := ENNReal.ofReal (kernelReferenceConstant (k+1) n (‖z‖^2))
  let e := alignedPathAngleFactor k z y
  let a := alignedPathNormalizedCofactorMixture k z y
  let b (θ : ℝ) := ENNReal.ofReal (kernelReferencePrefactor k hk z y θ)
  have he : Measurable e := measurable_alignedPathAngleFactor k z y
  have ha : Measurable (fun θ ↦ e θ*a θ) := he.mul (measurable_alignedPathNormalizedCofactorMixture_angle k z y)
  have hb : Measurable (fun θ ↦ e θ*b θ) := he.mul
    (ENNReal.measurable_ofReal.comp (continuous_kernelReferencePrefactor_angle hk z y).measurable)
  have hc : 0 ≤ kernelReferenceConstant (k+1) n (‖z‖^2) :=
    (kernelReferenceConstant_pos (by omega) n _).le
  have hpoint : ∀ᵐ θ ∂kernelThetaLaw k, m*(e θ*a θ)=C*(e θ*b θ) := by
    filter_upwards [ae_kernelThetaLaw_bounds k] with θ hθ
    have h := alignedPathNormalizedPrefactor_eq_D2 hk z y θ hθ.1 hθ.2
    rw [ENNReal.ofReal_mul hc] at h
    change m*a θ = C*b θ at h
    rw [mul_left_comm m,h,mul_left_comm (e θ)]
  change (Γ*m)*(∫⁻ θ, e θ*a θ ∂kernelThetaLaw k) = (Γ*C)*(∫⁻ θ, e θ*b θ ∂kernelThetaLaw k)
  rw [mul_assoc,← lintegral_const_mul _ ha,lintegral_congr_ae hpoint,lintegral_const_mul _ hb,← mul_assoc]

/-- The actual projective kernel law integrates each measurable invariant
mark using the energy and the exact positive table prefactor of (D.2). -/
theorem lintegral_openPinnedKernel_D2Mark (hk : 0 < k) (z : ℂ)
    {H : BandVector (k+1) (n+1) → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v)
    (hUnitary : ∀ (U : Fin (n+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      (∀ b, U b * (U b)ᴴ = 1) → ∀ v, H (diagonalBlockMatrix U *ᵥ v) = H v) :
    let i := pathKernelAnchor k n
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i))
        ∂openMatrixLaw (k+1) (n+1)) =
    ∫⁻ y, ((normalizedPathGammaConstant k n * ENNReal.ofReal (kernelReferenceConstant (k+1) n (‖z‖^2))) *
      (∫⁻ θ, alignedPathAngleFactor k z y θ * ENNReal.ofReal (kernelReferencePrefactor k hk z y θ)
        ∂kernelThetaLaw k)) * H (alignedPathVector k y) := by
  refine (lintegral_openPinnedKernel_normalizedThetaGibbsMark z hH hScale hUnitary).trans ?_
  exact lintegral_congr fun y ↦ congrArg (fun v : ℝ≥0∞ ↦ v*H (alignedPathVector k y))
    (alignedPathNormalizedThetaGibbs_eq_D2 hk z y)

end NHBandPoisson
