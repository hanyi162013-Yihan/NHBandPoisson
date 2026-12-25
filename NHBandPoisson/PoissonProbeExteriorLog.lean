module

public import NHBandPoisson.PoissonProbeOpenSlope
public import NHBandPoisson.BoxResolventMoments

/-! The one-point logarithmic estimate conditional on the exterior.
The two terms depend only on the test point u. The bound is uniform
in the point z at which the row is pinned. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical NNReal

namespace NHBandPoisson

variable {W n : ℕ}

abbrev probeOpenVariance (W : ℕ) := (6 * (W : ℝ≥0))⁻¹

abbrev probeExteriorLaw (i : Site W n) :=
  Measure.pi (fun _ : BoxRowExterior (probeOpenSupport W n) i ↦ entryLaw W)

def probeOpenShift (i : Site W n) (u : ℂ) (p : probeOpenExterior i) :=
  probeShiftCost (probeOpenVariance W) (probeOpenValue i p u) u

def probeOpenFirstMoment (i : Site W n) (u : ℂ) (p : probeOpenExterior i) :=
  probeMarkedDerivativeMean (probeOpenVariance W) (probeOpenValue i p u) (probeOpenDerivative i p u) u

theorem probeOpenScale_pos (hW : 0 < W) (i : Site W n) (p : probeOpenExterior i) (z : ℂ) :
    0 < probeGaussianScale (probeOpenVariance W) (probeOpenValue i p z) :=
  Real.sqrt_pos.mpr (poissonProbeVariance_pos hW i (probeOpenBase i p) z)

theorem measurable_probeOpenShift (i : Site W n) (u : ℂ) : Measurable (probeOpenShift i u) := by
  have hm := (measurable_gaussianRowSpectralVariance (probeOpenVariance W) i
    (probeOpenEmbedding i)).comp
      ((continuous_assembleBoxRowExterior (probeOpenSupport W n) i).measurable.prodMk
        (measurable_const (a := u)))
  unfold probeOpenShift probeShiftCost
  simp_rw [probeGaussianScale_sq]
  exact measurable_const.div hm

set_option maxHeartbeats 600000 in
theorem probeOpenLog_conditional (hW : 0 < W) (i : Site W n)
    (z u : ℂ) (p : probeOpenExterior i)
    (hm : (principalMinor (shiftedBandMatrix (probeOpenBase i p) u) i).det ≠ 0) :
    gaussianRowMarkedIntensity W (probeOpenBase i p) z i (probeOpenEmbedding i)
      (poissonProbeLogAverage i u) ≤
      ENNReal.ofReal (probeLogMajorant (probeOpenShift i u p) (probeOpenFirstMoment i u p / W)) := by
  let σ := probeOpenVariance W
  let l := probeOpenValue i p z
  let a := probeOpenValue i p u
  let b := probeOpenDerivative i p u
  let d := probeDerivativeResidual a b
  let c := probeDerivativeOffset a b u
  let r := probeGaussianScale σ a
  have hr : 0 < r := probeOpenScale_pos hW i p u
  have hw : (0:ℝ) < W := by positivity
  have he (x y : OpenRowColumns i → ℂ) :
      poissonProbeSlope i (probeOpenMatrix i p x) y u =
      probeTransverseRatio a d u c r (W*r) x y :=
    (poissonProbeSlope_open_eq i p x y u hm).trans (probeTransverseRatio_eq a b u x y hr hw).symm
  have hq : Real.exp (-‖z‖^2 / gaussianRowSpectralVariance σ (probeOpenBase i p) z i
      (probeOpenEmbedding i)) / Real.pi ≤ probeGaussianPinWeight σ l z := by
    rw [probeGaussianPinWeight,probeGaussianScale_sq,neg_div]
    exact div_le_self (Real.exp_pos _).le (by linarith [Real.pi_gt_three])
  let μ := probeGaussianLaw (OpenRowColumns i) σ
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hq)
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (poissonProbeLog (poissonProbeSlope i
      (probeOpenMatrix i p (gaussianRowAtAction l z x)) y u)) ∂μ ∂μ)).trans ?_
  simp_rw [he]
  unfold probeOpenFirstMoment
  rw [probeMarkedDerivativeMean_eq]
  exact probeTransverseRatio_log_le σ l a d z u c (probeOpenScale_pos hW i p z) hr (mul_pos hw hr)

theorem probeOpenLog_exterior (hW : 0 < W) (i : Site W n) (z u : ℂ) :
    boxRowMarkedDensity (probeOpenSupport W n) i (poissonProbeLogAverage i u) z ≤
      ∫⁻ p, ENNReal.ofReal (probeLogMajorant (probeOpenShift i u p)
        (probeOpenFirstMoment i u p / W)) ∂probeExteriorLaw i := by
  have hm := ae_openShiftedPrincipalMinor_ne_zero hW u i
  rw [openMatrixLaw_eq_map_splitBoxRow W n i] at hm
  apply lintegral_mono_ae
  filter_upwards [ae_boxRowExterior_minor_ne_zero (probeOpenSupport W n) u i hm] with p hp
  exact probeOpenLog_conditional hW i z u p hp

end NHBandPoisson

