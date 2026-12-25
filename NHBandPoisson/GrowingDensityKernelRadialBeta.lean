module

public import NHBandPoisson.GrowingDensityKernelDiskReadout
public import NHBandPoisson.GrowingDensityPinConditionalGibbs

/-! In the exact matrix-law radial numerator, the inverse response
exponential cancels the missing-direction tilt. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_growingDensityOpenPinRadialReadout_beta_numerator (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) :
    let i : Site (k+2) (n+1) := (r,0)
    let w : ℝ := ((k+2:ℕ):ℝ)
    let q := ‖z‖^2
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, let v := pinnedRowCandidate A z i
        ENNReal.ofReal (Real.exp (-w*growingDensityPinTilt z v i*growingDensityPinShare v i))
          ∂openMatrixLaw (k+2) (n+1)) =
      ∫⁻ y, (kernelGammaNormalization (k+1) n*ENNReal.ofReal (openKernelThetaConstant z i 0*
        openPathVertexRatio y r*Real.exp (-w*openPathPotential (fun _ ↦ q) y)))*
        ∫⁻ θ in Ioo (0:ℝ) 1, ENNReal.ofReal (growingDensityPinBeta k θ)*
          growingDensityPinAlignedCofactorMix (k+1) z r y θ := by
  intro i w q
  let t := growingDensityIncrementTilt r q
  let F (p : (Fin n → ℝ) × ℝ) := ENNReal.ofReal (Real.exp (-w*t p.1*p.2))
  have hF : Measurable F := by
    have ht : Measurable t := measurable_growingDensityIncrementTilt r q
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (((ht.comp measurable_fst).const_mul (-w)).mul measurable_snd))
  rw [lintegral_growingDensityOpenPinRadialReadout_eq_increment_share (by omega) z i]
  refine (lintegral_growingDensityOpenPinnedKernel_beta_share k z r hF).trans ?_
  apply lintegral_congr
  intro y
  congr 1
  apply lintegral_congr
  intro θ
  have hCancel : ENNReal.ofReal (Real.exp (w*θ*t y))*F (y,θ) = 1 := by
    unfold F
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      show w*θ*t y+ -w*t y*θ=0 by ring, Real.exp_zero, ENNReal.ofReal_one]
  change ENNReal.ofReal (growingDensityPinBeta k θ)*
    ((ENNReal.ofReal (Real.exp (w*θ*t y))*F (y,θ))*growingDensityPinAlignedCofactorMix (k+1) z r y θ) = _
  rw [hCancel, one_mul]

end NHBandPoisson
