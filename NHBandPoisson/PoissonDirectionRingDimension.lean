module

public import NHBandPoisson.PoissonDirectionRingCounting
public import NHBandPoisson.UnfoldedRingMean
public import NHBandPoisson.PinnedWeightMeanComparison

/-! A rough bound on the ordinary intensity suffices because the
exceptional set has faster than polynomial decay. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {W : ℕ}

theorem density_bound (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    ∀ᵐ z : ℂ ∂volume, finiteRingDensity W ℓ z ≤
      ENNReal.ofReal (3*(W:ℝ)*((W*ℓ:ℕ):ℝ)^2 / Real.pi) := by
  let μ := gaussianPinnedSampleLaw Adjacent i (matrixLaw W ℓ)
  let a : ℝ := 3*(W:ℝ)*((W*ℓ:ℕ):ℝ)^2
  filter_upwards [ae_finiteRingDensity_toReal_eq_pinnedWeightMean hW hℓ i] with z hz
  have hi := integrable_gaussianPinnedSampleWeight Adjacent z i (Or.inl rfl) 1 μ
  have h : (∫ p,gaussianPinnedSampleWeight Adjacent z i 1 p ∂μ) ≤ a := by
    refine (integral_mono hi (integrable_const a) fun p ↦ ?_).trans_eq ?_
    · simpa only [pow_one] using gaussianPinnedSampleWeight_le_card Adjacent z i (Or.inl rfl) 1 p
    · simp [μ]
  rw [← ENNReal.ofReal_toReal (finiteRingDensity_ne_top hW (by omega : 0<ℓ) z),hz]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h Real.pi_pos.le)

theorem ordinary_bound (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p.1 ∂rightEigenpairCountingMeasure W ℓ) ≤
      ((W*ℓ:ℕ):ℝ≥0∞) * (ENNReal.ofReal (3*(W:ℝ)*((W*ℓ:ℕ):ℝ)^2 / Real.pi) * ∫⁻ z, f z) := by
  let d := ((W*ℓ:ℕ):ℝ≥0∞)
  have hd : d ≠ 0 := by unfold d; exact_mod_cast (Nat.mul_pos hW (by omega : 0<ℓ)).ne'
  have h := lintegral_finiteRingDensity_mul_test_eq hW (by omega : 0<ℓ) f hf
  rw [← lintegral_rightEigenpairCountingMeasure_fst hf] at h
  refine le_trans (b:=d*(∫⁻ z,finiteRingDensity W ℓ z*f z)) ?_ ?_
  · rw [h,← mul_assoc,ENNReal.mul_inv_cancel hd (ENNReal.natCast_ne_top _),one_mul]
  · apply mul_le_mul' le_rfl
    rw [← lintegral_const_mul _ hf]
    exact lintegral_mono_ae ((density_bound hW hℓ i).mono fun z hz ↦ mul_le_mul' hz le_rfl)

theorem dimension_loss_all (m ℓ : ℕ) (W : ℕ) (hw : W=m+2) (hn : (ℓ:ℝ) ≤ (W:ℝ)^2) (K : ℕ) :
    ENNReal.ofReal 4 * (((m+1:ℕ):ℝ≥0∞) * (ENNReal.ofReal ((W:ℝ)^(-((K:ℝ)+11))) *
      (((W*ℓ:ℕ):ℝ≥0∞) * ENNReal.ofReal (3*(W:ℝ)*((W*ℓ:ℕ):ℝ)^2 / Real.pi)))) ≤
    ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (12/(W:ℝ)^K) := by
  have hp : 0 < W := by omega
  have hN : ((W*ℓ:ℕ):ℝ) ≤ (W:ℝ)^3 := by rw [Nat.cast_mul]; nlinarith
  have hM : ((m+1:ℕ):ℝ) ≤ (W:ℝ) := by exact_mod_cast (show m+1 ≤ W by omega)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 4*((W:ℝ)*((W:ℝ)^(-((K:ℝ)+11))*((W:ℝ)^3*(3*W*((W:ℝ)^3)^2/Real.pi)))) := by gcongr
    _ = _ := by
      rw [Real.rpow_neg (by positivity : (0:ℝ) ≤ W),Real.rpow_add (by positivity : (0:ℝ)<W),Real.rpow_natCast,Real.rpow_ofNat]
      field_simp
      ring

theorem dimension_loss (m ℓ : ℕ) (W : ℕ) (hw : W=m+2) (hn : (ℓ:ℝ) ≤ (W:ℝ)^2) :
    ENNReal.ofReal 4 * (((m+1:ℕ):ℝ≥0∞) * (ENNReal.ofReal ((W:ℝ)^(-(14:ℝ))) *
      (((W*ℓ:ℕ):ℝ≥0∞) * ENNReal.ofReal (3*(W:ℝ)*((W*ℓ:ℕ):ℝ)^2 / Real.pi)))) ≤
    ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (12/(W:ℝ)^3) := by
  simpa only [show ((3:ℕ):ℝ)+11 = 14 by norm_num] using dimension_loss_all m ℓ W hw hn 3

end NHBandPoisson.DirectionRing

