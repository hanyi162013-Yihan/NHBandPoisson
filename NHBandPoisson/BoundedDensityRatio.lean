module

public import NHBandPoisson.CircularRatio
public import NHBandPoisson.GaussianInverseMoment

/-! The radial identity for finite laws with bounded planar densities. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem ae_norm_ne_of_absolutelyContinuous_volume {μ : Measure ℂ}
    (hμ : μ ≪ volume) (z : ℂ) : ∀ᵐ w ∂μ, ‖w‖ ≠ ‖z‖ := by
  let f (w : ℂ) := ‖w‖ ^ 2
  have hf : Measurable f := (continuous_norm.pow 2).measurable
  have ht : ∀ᵐ t ∂(volume : Measure ℂ).map f, t ≠ ‖z‖ ^ 2 := by
    change ∀ᵐ t ∂(volume : Measure ℂ).map (fun w : ℂ ↦ ‖w‖ ^ 2), _
    rw [map_volume_squaredModulus, ae_iff]
    simp [Measure.smul_apply]
  have h := (ae_map_iff hf.aemeasurable (measurableSet_singleton (‖z‖ ^ 2)).compl).mp ht
  have hv : ∀ᵐ w : ℂ ∂volume, ‖w‖ ≠ ‖z‖ :=
    h.mono fun w hw he ↦ hw (congrArg (fun x : ℝ ↦ x ^ 2) he)
  exact hμ.ae_le hv

private theorem norm_inv_eq_inverseSquaredHalf (w : ℂ) :
    ‖w⁻¹‖ = (‖w‖ ^ (2 : ℕ)) ^ (-(1 / 2) : ℝ) := by
  rw [norm_inv, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg w)]
  norm_num
  rw [Real.rpow_neg_one]

/-- A bounded planar density has an integrable Cauchy kernel at every
prescribed point. -/
theorem integrable_inverse_sub_of_boundedDensity {μ : Measure ℂ} [IsFiniteMeasure μ]
    {D : ℂ → ℝ≥0∞} (hμ : μ = volume.withDensity D) (hD : Measurable D)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hDC : ∀ w, D w ≤ C) (z : ℂ) :
    Integrable (fun w : ℂ ↦ (w - z)⁻¹) μ := by
  let U : Set ℂ := {w | ‖w - z‖ ^ 2 < 1}
  let G (w : ℂ) := ENNReal.ofReal ((‖w - z‖ ^ 2) ^ (-(1 / 2) : ℝ))
  have hN : Measurable (fun w : ℂ ↦ ‖w - z‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
  have hG : Measurable G :=
    ENNReal.measurable_ofReal.comp ((measurable_realRpow_const (-(1 / 2))).comp hN)
  have hU : MeasurableSet U := measurableSet_lt hN measurable_const
  refine ⟨((measurable_id.sub_const z).inv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [norm_inv_eq_inverseSquaredHalf]
  change (∫⁻ w, G w ∂μ) < ∞
  have hIn : (∫⁻ w in U, G w ∂μ) < ∞ := by
    rw [hμ, setLIntegral_withDensity_eq_setLIntegral_mul _ hD hG hU]
    calc
      _ ≤ ∫⁻ w in U, C * G w :=
        lintegral_mono fun w ↦ mul_le_mul_of_nonneg_right (hDC w) zero_le
      _ = C * (ENNReal.ofReal Real.pi * ENNReal.ofReal ((1 : ℝ) ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2))) := by
        rw [lintegral_const_mul _ hG, lintegral_nearPole_volume z (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one]
      _ < ∞ := ENNReal.mul_lt_top hC.lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hOut : (∫⁻ w in Uᶜ, G w ∂μ) < ∞ := by
    calc
      _ ≤ ∫⁻ _w in Uᶜ, 1 ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hU.compl] with w hw
        have hh : (1 : ℝ) ≤ ‖w - z‖ ^ 2 := le_of_not_gt hw
        have hp := Real.rpow_le_rpow_of_nonpos zero_lt_one hh (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
        simpa only [G, Real.one_rpow, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
      _ < ∞ := by rw [setLIntegral_const, one_mul]; exact measure_lt_top _ _
  rw [← lintegral_add_compl G hU]
  exact ENNReal.add_lt_top.mpr ⟨hIn, hOut⟩

theorem integrable_ratio_of_boundedDensity {μ : Measure ℂ} [IsFiniteMeasure μ]
    {D : ℂ → ℝ≥0∞} (hμ : μ = volume.withDensity D) (hD : Measurable D)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hDC : ∀ w, D w ≤ C) (z : ℂ) :
    Integrable (fun w : ℂ ↦ w / (w - z)) μ := by
  have hI := integrable_inverse_sub_of_boundedDensity hμ hD hC hDC z
  have hEq : (fun w : ℂ ↦ 1 + z * (w - z)⁻¹) =ᵐ[μ] (fun w ↦ w / (w - z)) := by
    have hAC : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
    filter_upwards [ae_norm_ne_of_absolutelyContinuous_volume hAC z] with w hw
    have hne : w - z ≠ 0 := sub_ne_zero.mpr (fun h ↦ hw (congrArg norm h))
    field_simp [hne]
    ring
  exact ((integrable_const _).add (hI.const_mul z)).congr hEq

theorem integral_ratio_boundedDensity_circular {μ : Measure ℂ} [IsFiniteMeasure μ]
    {D : ℂ → ℝ≥0∞} (hμ : μ = volume.withDensity D) (hD : Measurable D)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hDC : ∀ w, D w ≤ C)
    (hRot : ∀ θ, μ.map (rotateComplex θ) = μ) (z : ℂ) :
    (∫ w, w / (w - z) ∂μ) = (μ.real {w : ℂ | ‖z‖ < ‖w‖} : ℂ) := by
  have hAC : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
  exact integral_ratio_circular z hRot (ae_norm_ne_of_absolutelyContinuous_volume hAC z)
    (integrable_ratio_of_boundedDensity hμ hD hC hDC z)

end NHBandPoisson
