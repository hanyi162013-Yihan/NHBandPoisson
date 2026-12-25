module

public import NHBandPoisson.PoissonSwitchBridgeEnergyLaplacePositiveSeries
public import NHBandPoisson.ReciprocalGaussianGammaKernel
public import NHBandPoisson.NonnegativeFunctionLaplaceUniqueness
public import NHBandPoisson.NonnegativeLaplaceCutoffBounds

/-! The bridge-energy distribution function is represented by the
positive reciprocal Gaussian and gamma series. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergySmallTailSeries (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale))*
    ∑' n : ℕ, ENNReal.ofReal (reciprocalSqrtSeriesCoefficient n)*
      reciprocalGaussianGammaKernel (poissonSwitchBridgeEnergySmallTailSeriesParameter n) x

theorem measurable_poissonSwitchBridgeEnergySmallTailSeries :
    Measurable poissonSwitchBridgeEnergySmallTailSeries :=
  measurable_const.mul (Measurable.tsum fun _ ↦
    measurable_const.mul (measurable_reciprocalGaussianGammaKernel _))

theorem poissonSwitchBridgeEnergySmallTailSeries_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    poissonSwitchBridgeEnergySmallTailSeries x = 0 := by
  simp only [poissonSwitchBridgeEnergySmallTailSeries,reciprocalGaussianGammaKernel_eq_zero_of_nonpos hx,
    mul_zero,tsum_zero]

set_option maxHeartbeats 4200000 in
theorem lintegral_realLaplaceWeight_mul_poissonSwitchBridgeEnergySmallTailSeries {u : ℝ} (hu : 0 < u) :
    (∫⁻ x, realLaplaceWeight u x*poissonSwitchBridgeEnergySmallTailSeries x) =
      ENNReal.ofReal (poissonSwitchBridgeEnergyLaplace u/u) := by
  let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
  let W := realLaplaceWeight u
  let C (n : ℕ) := reciprocalSqrtSeriesCoefficient n
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let G (n : ℕ) := reciprocalGaussianGammaKernel (b n)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hC (n : ℕ) : 0 ≤ C n := (reciprocalSqrtSeriesCoefficient_pos n).le
  let F (n : ℕ) (x : ℝ) := (ENNReal.ofReal K*ENNReal.ofReal (C n))*(W x*G n x)
  have hM (n : ℕ) : Measurable (fun x ↦ W x*G n x) :=
    (measurable_realLaplaceWeight u).mul (measurable_reciprocalGaussianGammaKernel (b n))
  have hD (x : ℝ) : W x*poissonSwitchBridgeEnergySmallTailSeries x = ∑' n, F n x := by
    unfold poissonSwitchBridgeEnergySmallTailSeries
    change W x*(ENNReal.ofReal K*∑' n, ENNReal.ofReal (C n)*G n x) = _
    rw [← mul_assoc,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    unfold F
    ac_rfl
  have hT (n : ℕ) : (∫⁻ x, F n x) =
      ENNReal.ofReal (K*C n*(Real.exp (-2*b n*Real.sqrt u)*(1/u)^(3/4:ℝ))) := by
    unfold F
    rw [lintegral_const_mul _ (hM n),lintegral_realLaplaceWeight_mul_reciprocalGaussianGammaKernel
      (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos n) hu,← ENNReal.ofReal_mul hK,
      ← ENNReal.ofReal_mul (mul_nonneg hK (hC n))]
  have hSum := hasSum_poissonSwitchBridgeEnergyLaplaceSmallTailSeries hu
  have hPos (n : ℕ) : 0 ≤ K*C n*(Real.exp (-2*b n*Real.sqrt u)*(1/u)^(3/4:ℝ)) :=
    mul_nonneg (mul_nonneg hK (hC n)) (by positivity)
  change (∫⁻ x, W x*poissonSwitchBridgeEnergySmallTailSeries x) = _
  simp_rw [hD]
  have hMF (n : ℕ) : Measurable (F n) := measurable_const.mul (hM n)
  rw [lintegral_tsum (fun n ↦ (hMF n).aemeasurable)]
  simp_rw [hT]
  rw [← ENNReal.ofReal_tsum_of_nonneg hPos hSum.summable,hSum.tsum_eq]

theorem lintegral_realLaplaceWeight_mul_poissonSwitchBridgeEnergyRawLaw_Iio {u : ℝ} (hu : 0 < u) :
    (∫⁻ x, realLaplaceWeight u x*(poissonSwitchBridgeEnergyRawLaw : Measure ℝ) (Iio x)) =
      ENNReal.ofReal (poissonSwitchBridgeEnergyLaplace u/u) := by
  rw [lintegral_realLaplaceWeight_mul_measure_Iio poissonSwitchBridgeEnergyRawLaw hu]
  have hTerm : (∫⁻ x, realLaplaceWeight u x ∂(poissonSwitchBridgeEnergyRawLaw : Measure ℝ)) =
      ENNReal.ofReal (poissonSwitchBridgeEnergyLaplace u) := by
    unfold realLaplaceWeight
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_mul_probability_of_nonnegative poissonSwitchBridgeEnergyRawLaw
        ae_poissonSwitchBridgeEnergyRawLaw_nonneg hu.le) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLaw hu.le]
  rw [hTerm,← ENNReal.ofReal_mul (poissonSwitchBridgeEnergyLaplace_pos hu.le).le,mul_one_div]

theorem ae_poissonSwitchBridgeEnergyRawLaw_Iio_eq_smallTailSeries :
    (fun x ↦ (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) (Iio x)) =ᵐ[volume]
      poissonSwitchBridgeEnergySmallTailSeries := by
  let P := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
  have hF : Monotone (fun x : ℝ ↦ P (Iio x)) := fun _ _ h ↦ measure_mono (Iio_subset_Iio h)
  apply ae_eq_of_nonnegative_functionLaplace hF.measurable measurable_poissonSwitchBridgeEnergySmallTailSeries
  · intro x hx
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_poissonSwitchBridgeEnergyRawLaw_nonneg] with y hy
    exact fun h ↦ (hx.trans_le hy).not_ge h.le
  · exact fun _ hx ↦ poissonSwitchBridgeEnergySmallTailSeries_eq_zero_of_nonpos hx.le
  · rw [lintegral_realLaplaceWeight_mul_poissonSwitchBridgeEnergyRawLaw_Iio zero_lt_one]
    exact ENNReal.ofReal_ne_top
  · intro u hu
    rw [lintegral_realLaplaceWeight_mul_poissonSwitchBridgeEnergyRawLaw_Iio hu,
      lintegral_realLaplaceWeight_mul_poissonSwitchBridgeEnergySmallTailSeries hu]

end NHBandPoisson.PlanarPoissonSample
