module

public import NHBandPoisson.CenteredBridgeEnergyConvolution
public import NHBandPoisson.ReciprocalGaussianHalfPowerKernel
public import NHBandPoisson.NonnegativeFunctionLaplaceUniqueness

/-! A geometric expansion of the hyperbolic transform gives a
positive reciprocal Gaussian series for the distribution function. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def quadraticRingCenteredBridgeEnergyRootScale (q : ℝ) : ℝ :=
  Real.sqrt ((1/(2*(1-q)/3))/2)

theorem quadraticRingCenteredBridgeEnergyRootScale_pos {q : ℝ} (hq : q < 1) :
    0 < quadraticRingCenteredBridgeEnergyRootScale q := by
  unfold quadraticRingCenteredBridgeEnergyRootScale
  positivity [sub_pos.mpr hq]

def centeredBridgeEnergyCDFSeriesParameter (q : ℝ) (n : ℕ) : ℝ :=
  (2*(n:ℝ)+1)*quadraticRingCenteredBridgeEnergyRootScale q/2

theorem centeredBridgeEnergyCDFSeriesParameter_pos {q : ℝ} (hq : q < 1) (n : ℕ) :
    0 < centeredBridgeEnergyCDFSeriesParameter q n := by
  unfold centeredBridgeEnergyCDFSeriesParameter
  positivity [quadraticRingCenteredBridgeEnergyRootScale_pos hq]

def centeredBridgeEnergyCDFSeries (q x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*quadraticRingCenteredBridgeEnergyRootScale q) *
    ∑' n : ℕ, ENNReal.ofReal (reciprocalGaussianHalfPowerKernel
      (centeredBridgeEnergyCDFSeriesParameter q n) x)

theorem measurable_centeredBridgeEnergyCDFSeries (q : ℝ) :
    Measurable (centeredBridgeEnergyCDFSeries q) :=
  measurable_const.mul (Measurable.tsum fun _ ↦
    (measurable_reciprocalGaussianHalfPowerKernel _).ennreal_ofReal)

theorem centeredBridgeEnergyCDFSeries_eq_zero_of_nonpos {q x : ℝ} (hx : x ≤ 0) :
    centeredBridgeEnergyCDFSeries q x = 0 := by
  simp [centeredBridgeEnergyCDFSeries,reciprocalGaussianHalfPowerKernel,not_lt.mpr hx]

private theorem integral_centeredBridgeEnergyLaplace_eq {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {u : ℝ} (hu : 0 < u) :
    (∫ x, Real.exp (-u*x) ∂(quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ)) =
      let x := quadraticRingCenteredBridgeEnergyRootScale q*Real.sqrt u
      x/Real.sinh x := by
  have hv : 0 < 1/(2*(1-q)/3) := by positivity [sub_pos.mpr hq']
  rw [integral_exp_neg_mul_quadraticRingCenteredBridgeEnergyLaw hq hq' hu]
  dsimp only [quadraticRingCenteredBridgeEnergyRootScale]
  rw [show u*(1/(2*(1-q)/3))/2 = (1/(2*(1-q)/3))/2*u by ring,
    Real.sqrt_mul (by positivity)]

set_option maxHeartbeats 6600000 in
private theorem hasSum_centeredBridgeEnergyCDFLaplaceSeries {q : ℝ} (hq : q < 1)
    {u : ℝ} (hu : 0 < u) :
    let d := quadraticRingCenteredBridgeEnergyRootScale q
    let x := d*Real.sqrt u
    HasSum (fun n : ℕ ↦ 2*d*(Real.exp (-2*centeredBridgeEnergyCDFSeriesParameter q n*Real.sqrt u)/
      Real.sqrt u)) ((x/Real.sinh x)/u) := by
  intro d x
  have hd : 0 < d := quadraticRingCenteredBridgeEnergyRootScale_pos hq
  have hU : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hx : 0 < x := mul_pos hd hU
  have hSinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  let r := Real.exp (-2*x)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-2*x)) hr).mul_left
    (2*d*Real.exp (-x)/Real.sqrt u)
  have hR : 1-r = 2*Real.exp (-x)*Real.sinh x := by
    rw [Real.sinh_eq]
    have h₁ : Real.exp (-x)*Real.exp x = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    have h₂ : Real.exp (-x)*Real.exp (-x) = r := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = Real.exp (-x)*Real.exp x-Real.exp (-x)*Real.exp (-x) := by rw [h₁,h₂]
      _ = _ := by ring
  have hVal : 2*d*Real.exp (-x)/Real.sqrt u*(1-r)⁻¹ = (x/Real.sinh x)/u := by
    rw [hR]
    let y := Real.sqrt u
    have hy : 0 < y := hU
    have he : y*y = u := Real.mul_self_sqrt hu.le
    change 2*d*Real.exp (-x)/y*(2*Real.exp (-x)*Real.sinh x)⁻¹ =
      (d*y/Real.sinh x)/u
    rw [← he]
    field_simp [Real.exp_ne_zero (-x),hy.ne',hSinh.ne']
  change HasSum (fun n : ℕ ↦ 2*d*Real.exp (-x)/Real.sqrt u*r^n) _ at h
  rw [hVal] at h
  convert h using 1
  funext n
  have he : -2*centeredBridgeEnergyCDFSeriesParameter q n*Real.sqrt u = -x+(n:ℝ)*(-2*x) := by
    dsimp [centeredBridgeEnergyCDFSeriesParameter,x,d]
    ring
  rw [he,Real.exp_add,Real.exp_nat_mul]
  change 2*d*(Real.exp (-x)*r^n/Real.sqrt u) = 2*d*Real.exp (-x)/Real.sqrt u*r^n
  ring

set_option maxHeartbeats 6200000 in
theorem lintegral_realLaplaceWeight_mul_centeredBridgeEnergyCDFSeries {q : ℝ} (hq : q < 1)
    {u : ℝ} (hu : 0 < u) :
    let x := quadraticRingCenteredBridgeEnergyRootScale q*Real.sqrt u
    (∫⁻ t, realLaplaceWeight u t*centeredBridgeEnergyCDFSeries q t) =
      ENNReal.ofReal ((x/Real.sinh x)/u) := by
  intro x
  let d := quadraticRingCenteredBridgeEnergyRootScale q
  let b := centeredBridgeEnergyCDFSeriesParameter q
  let W := realLaplaceWeight u
  let G (n : ℕ) (t : ℝ) := ENNReal.ofReal (reciprocalGaussianHalfPowerKernel (b n) t)
  let F (n : ℕ) (t : ℝ) := ENNReal.ofReal (2*d)*(W t*G n t)
  have hd : 0 ≤ 2*d := by positivity [quadraticRingCenteredBridgeEnergyRootScale_pos hq]
  have hM (n : ℕ) : Measurable (fun t ↦ W t*G n t) := (measurable_realLaplaceWeight u).mul
    (measurable_reciprocalGaussianHalfPowerKernel (b n)).ennreal_ofReal
  have hD (t : ℝ) : W t*centeredBridgeEnergyCDFSeries q t = ∑' n, F n t := by
    change W t*(ENNReal.ofReal (2*d)*∑' n, G n t) = _
    rw [← mul_assoc,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    unfold F
    ac_rfl
  have hTerm (n : ℕ) : (∫⁻ t, F n t) =
      ENNReal.ofReal (2*d*(Real.exp (-2*b n*Real.sqrt u)/Real.sqrt u)) := by
    unfold F
    rw [lintegral_const_mul _ (hM n),lintegral_realLaplaceWeight_mul_reciprocalGaussianHalfPowerKernel
      (centeredBridgeEnergyCDFSeriesParameter_pos hq n) hu,← ENNReal.ofReal_mul hd]
  have hSum := hasSum_centeredBridgeEnergyCDFLaplaceSeries hq hu
  have hPos (n : ℕ) : 0 ≤ 2*d*(Real.exp (-2*b n*Real.sqrt u)/Real.sqrt u) := by positivity
  change (∫⁻ t, W t*centeredBridgeEnergyCDFSeries q t) = _
  simp_rw [hD]
  have hMF (n : ℕ) : Measurable (F n) := measurable_const.mul (hM n)
  rw [lintegral_tsum (fun n ↦ (hMF n).aemeasurable)]
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hPos hSum.summable,hSum.tsum_eq]

theorem ae_quadraticRingCenteredBridgeEnergyLaw_Iio_eq_CDFSeries
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (fun x ↦ (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ) (Iio x)) =ᵐ[volume]
      centeredBridgeEnergyCDFSeries q := by
  let P := quadraticRingCenteredBridgeEnergyLaw q hq hq'
  let d := quadraticRingCenteredBridgeEnergyRootScale q
  have hT {u : ℝ} (hu : 0 < u) :
      (∫⁻ x, realLaplaceWeight u x*(P : Measure ℝ) (Iio x)) =
        let x := d*Real.sqrt u
        ENNReal.ofReal ((x/Real.sinh x)/u) := by
    rw [lintegral_realLaplaceWeight_mul_measure_Iio P hu]
    have hI := integrable_exp_neg_mul_probability_of_nonnegative P
      (ae_quadraticRingCenteredBridgeEnergyLaw_nonneg hq hq') hu.le
    have he : (∫⁻ x, realLaplaceWeight u x ∂(P : Measure ℝ)) =
        ENNReal.ofReal (∫ x, Real.exp (-u*x) ∂(P : Measure ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
      rfl
    rw [he,← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ Real.exp_nonneg _),
      integral_centeredBridgeEnergyLaplace_eq hq hq' hu]
    simp only [mul_one_div,d]
  have hF : Monotone (fun x : ℝ ↦ (P : Measure ℝ) (Iio x)) :=
    fun _ _ h ↦ measure_mono (Iio_subset_Iio h)
  apply ae_eq_of_nonnegative_functionLaplace hF.measurable (measurable_centeredBridgeEnergyCDFSeries q)
  · intro x hx
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_quadraticRingCenteredBridgeEnergyLaw_nonneg hq hq'] with y hy
    exact fun h ↦ (hx.trans_le hy).not_ge h.le
  · exact fun _ hx ↦ centeredBridgeEnergyCDFSeries_eq_zero_of_nonpos hx.le
  · rw [hT zero_lt_one]
    exact ENNReal.ofReal_ne_top
  · intro u hu
    rw [hT hu,lintegral_realLaplaceWeight_mul_centeredBridgeEnergyCDFSeries hq' hu]

end NHBandPoisson
