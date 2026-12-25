module

public import NHBandPoisson.PoissonDerivativeMark
public import NHBandPoisson.PointwiseSpectralKernelRegularity

/-! Formula (7.2) and the square-root mark identity in Lemma 7.1. The
open spectral intensity here counts all eigenvalues before normalization. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeOpenIntensity (j : Site W n) (u : ℂ) : Measure (BandMatrix W n) :=
  (((W*n:ℕ):ℝ≥0∞) * finiteOpenDensity W n u) • openPointwiseSpectralMatrixKernel j u

theorem probeOpenIntensity_univ (hW : 0 < W) (hn : 0 < n) (j : Site W n) (u : ℂ) :
    probeOpenIntensity j u univ = ((W*n:ℕ):ℝ≥0∞) * finiteOpenDensity W n u := by
  let := isMarkovKernel_openPointwiseSpectralMatrixKernel hW hn j
  rw [probeOpenIntensity,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]

theorem lintegral_probeOpenIntensity_row (hW : 0 < W) (hn : 0 < n) (i j : Site W n) (u : ℂ)
    {H : ℂ × BandMatrix W n → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ X, probeRowWeight i u X * H (u,X) ∂probeOpenIntensity j u) =
      boxRowMarkedDensity (probeOpenSupport W n) i H u := by
  let m := ((W*n:ℕ):ℝ≥0∞)
  have h0 : m ≠ 0 := by unfold m; exact_mod_cast (Nat.mul_pos hW hn).ne'
  have h1 : m ≠ ∞ := ENNReal.natCast_ne_top _
  have he := congrArg (fun μ : Measure (BandMatrix W n) ↦ ∫⁻ X, H (u,X) ∂μ)
    (probeRowSlice_eq_weighted hW hn i j u)
  have hm : Measurable fun X : BandMatrix W n ↦ H (u,X) :=
    hH.comp ((measurable_const (a := u)).prodMk measurable_id)
  rw [lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,
    lintegral_boxRowSpectralSlice _ i u hH,lintegral_withDensity_eq_lintegral_mul _
      (measurable_probeRowWeight i u) hm] at he
  rw [probeOpenIntensity,lintegral_smul_measure,smul_eq_mul,mul_assoc]
  exact (congrArg (fun t ↦ m*t) he.symm).trans (ENNReal.mul_inv_cancel_left h0 h1)

private theorem probeDerivativeMean_exterior (hW : 0 < W) (i : Site W n) (u : ℂ) :
    (∫⁻ p, ENNReal.ofReal (probeOpenFirstMoment i u p) ∂probeExteriorLaw i) =
      ENNReal.ofReal Real.pi *
        boxRowMarkedDensity (probeOpenSupport W n) i (fun q ↦ ENNReal.ofReal (probeInverseRootMark i q)) u := by
  have hm := ae_openShiftedPrincipalMinor_ne_zero hW u i
  rw [openMatrixLaw_eq_map_splitBoxRow W n i] at hm
  rw [boxRowMarkedDensity,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_boxRowExterior_minor_ne_zero (probeOpenSupport W n) u i hm] with p hp
  let σ := probeOpenVariance W
  let a := probeOpenValue i p u
  let b := probeOpenDerivative i p u
  let μ := probeGaussianLaw (OpenRowColumns i) σ
  let f (y : OpenRowColumns i → ℂ) := ‖gaussianRowAction b (gaussianRowAtAction a u y) - 1‖ /
    probeGaussianScale σ a
  have hi : Integrable f μ :=
    (integrable_probePinnedAffine σ a b u (-1)).norm.div_const _
  have h₀ (y) : 0 ≤ f y := div_nonneg (norm_nonneg _) (probeGaussianScale_nonneg _ _)
  have hw : Real.exp (-‖u‖ ^ 2 / poissonProbeVariance i (probeOpenBase i p) u) =
      probeGaussianPinWeight σ a u := by
    rw [probeGaussianPinWeight,probeGaussianScale_sq,neg_div]
    rfl
  change ENNReal.ofReal (probeGaussianPinWeight σ a u * ∫ y, f y ∂μ) =
    ENNReal.ofReal Real.pi *
      (ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / poissonProbeVariance i (probeOpenBase i p) u) / Real.pi) *
        ∫⁻ y, ENNReal.ofReal (probeInverseRootMark i (u,probeOpenMatrix i p
          (gaussianRowAtAction a u y))) ∂μ)
  rw [hw,← mul_assoc,← ENNReal.ofReal_mul Real.pi_pos.le,mul_div_cancel₀ _ Real.pi_ne_zero,
    ENNReal.ofReal_mul (probeGaussianPinWeight_pos _ _ _).le,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h₀)]
  congr 1
  exact lintegral_congr fun y ↦ congrArg ENNReal.ofReal (probeInverseRootMark_on_slice i p u hp y).symm

theorem probeRowWeight_mul_inverse_root (i : Site W n) (u : ℂ) (X : BandMatrix W n) :
    probeRowWeight i u X * ENNReal.ofReal (probeInverseRootMark i (u,X)) =
      ENNReal.ofReal (Real.sqrt (poissonOpenMark X u i)) := by
  have he : ENNReal.ofReal (poissonOpenMark X u i) = probeRowWeight i u X :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have h := poissonOpenMark_nonneg X u i
  rw [← he,← ENNReal.ofReal_mul h,probeInverseRootMark]
  congr 1
  generalize poissonOpenMark X u i = t at *
  rcases h.eq_or_lt with h|h
  · simp [← h]
  have hs := Real.sqrt_pos.mpr h
  exact (mul_inv_eq_iff_eq_mul₀ hs.ne').mpr (by rw [← sq,Real.sq_sqrt h.le])

theorem probeDerivativeSum_eq (hW : 0 < W) (hn : 0 < n) (j : Site W n) (u : ℂ) :
    probeDerivativeSum W n u = ENNReal.ofReal Real.pi *
      ∫⁻ X, ∑ i, ENNReal.ofReal (Real.sqrt (poissonOpenMark X u i)) ∂probeOpenIntensity j u := by
  have hm (i : Site W n) : Measurable fun X ↦ ENNReal.ofReal (Real.sqrt (poissonOpenMark X u i)) :=
    (measurable_probeRowWeight i u).ennreal_toReal.sqrt.ennreal_ofReal
  rw [probeDerivativeSum,lintegral_finsetSum _ (fun i _ ↦ hm i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [probeDerivativeMean_exterior hW i u,← lintegral_probeOpenIntensity_row hW hn i j u
    (measurable_probeInverseRootMark i).ennreal_ofReal]
  simp_rw [probeRowWeight_mul_inverse_root]

end NHBandPoisson

