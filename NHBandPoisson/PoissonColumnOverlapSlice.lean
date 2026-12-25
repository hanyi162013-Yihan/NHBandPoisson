module

public import NHBandPoisson.RowSpectralSliceContinuity
public import Mathlib.Topology.Semicontinuity.Basic

/-! Ordinary and periodic spectral slices depend continuously on the shift
for bounded tests of the shifted matrix. For arbitrary nonnegative tests
their integrals are lower semicontinuous, by increasing truncation. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem continuous_lintegral_boxSigma_shift_bounded (P : BoxEntrySupport W n)
    [DecidablePred P] (hW : 0<W) (hn : 0<n) (hP : ∀ j, P (j,j))
    {F : BandMatrix W n → ℝ≥0∞} (hF : Measurable F) {k : ℕ} (hb : ∀ X, F X ≤ k) :
    Continuous (fun z ↦ ∫⁻ X, F (X-z • 1) ∂boxSigma P z) := by
  let c : ℝ≥0∞ := (k:ℝ≥0∞)+1
  have hc : c ≠ 0 := by simp [c]
  have hc' : c ≠ ∞ := by simp [c]
  let G (X : BandMatrix W n) := c⁻¹ * F X
  have hG : Measurable G := measurable_const.mul hF
  have hGb (X) : G X ≤ 1 := by
    have h : F X ≤ c := (hb X).trans (le_add_of_nonneg_right zero_le)
    exact (mul_le_mul_of_nonneg_left h zero_le).trans_eq (ENNReal.inv_mul_cancel hc hc')
  have h := (ENNReal.continuous_const_mul hc').comp
    (continuous_lintegral_boxSigma_shift P hW hn hP hG hGb)
  have he (z : ℂ) : c * (∫⁻ X, G (X-z • 1) ∂boxSigma P z) =
      ∫⁻ X, F (X-z • 1) ∂boxSigma P z := by
    have hm : Measurable (fun X ↦ F (X-z • 1)) :=
      hF.comp (continuous_id.sub continuous_const).measurable
    unfold G
    rw [lintegral_const_mul _ hm,← mul_assoc,ENNReal.mul_inv_cancel hc hc',one_mul]
  simpa only [Function.comp_def,he] using h

theorem lowerSemicontinuous_lintegral_boxSigma_shift (P : BoxEntrySupport W n)
    [DecidablePred P] (hW : 0<W) (hn : 0<n) (hP : ∀ j, P (j,j))
    {F : BandMatrix W n → ℝ≥0∞} (hF : Measurable F) :
    LowerSemicontinuous (fun z ↦ ∫⁻ X, F (X-z • 1) ∂boxSigma P z) := by
  let f (k : ℕ) (X : BandMatrix W n) := min (F X) (k:ℝ≥0∞)
  have hm (k) : Measurable (f k) := hF.min measurable_const
  have hc (k : ℕ) : Continuous (fun z ↦ ∫⁻ X, f k (X-z • 1) ∂boxSigma P z) :=
    continuous_lintegral_boxSigma_shift_bounded P hW hn hP (hm k)
      (k:=k) (fun X ↦ min_le_right _ _)
  have he (z : ℂ) : (∫⁻ X, F (X-z • 1) ∂boxSigma P z) =
      ⨆ k, ∫⁻ X, f k (X-z • 1) ∂boxSigma P z := by
    have hf (k) : Measurable (fun X ↦ f k (X-z • 1)) :=
      (hm k).comp (continuous_id.sub continuous_const).measurable
    have hmono : Monotone (fun k X ↦ f k (X-z • 1)) :=
      fun _ _ h _ ↦ min_le_min_left _ (by exact_mod_cast h)
    rw [← lintegral_iSup hf hmono]
    apply lintegral_congr
    intro X
    change F (X-z • 1) = ⨆ k : ℕ, F (X-z • 1) ⊓ (k:ℝ≥0∞)
    rw [← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
  simp_rw [he]
  exact lowerSemicontinuous_iSup fun k ↦ (hc k).lowerSemicontinuous

end NHBandPoisson
