module

public import NHBandPoisson.PoissonDirectionRingPartition

/-! The Beta weight controls the missing-direction tilt even when the raw
energy exceeds one. We retain a pointwise estimate in the share parameter
before integrating it out. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


def shareFactor {Ω : Type*} (W : ℕ) (t : Ω → ℝ) (u : ℝ) (y : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((1-u)^(W-2)) * ENNReal.ofReal (Real.exp (u*W*t y))

theorem shareFactor_le {Ω : Type*} {W : ℕ} {t : Ω → ℝ} {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (y : Ω) (ht : t y ≤ 3) : shareFactor W t u y ≤ ENNReal.ofReal (Real.exp (3*u*W)) := by
  have h : (1-u)^(W-2) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hu.2.le) (sub_le_self _ hu.1.le)
  refine (mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr h)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left ht (mul_nonneg hu.1.le (Nat.cast_nonneg W))
  linarith

private theorem beta_tilt_le {W : ℕ} (hW : 2 ≤ W) {c u Z : ℝ} (hc : 0 < c)
    (hw : 8 ≤ c*W) (hu : u ∈ Ioo (0:ℝ) 1)
    (hZ : Z ≤ (1-u)^(-(W:ℝ)*(1-c/2))) :
    (1-u)^(W-2) * Z ≤ Real.exp (-(c*u/4)*W) := by
  have hp : 0 < 1-u := sub_pos.mpr hu.2
  have hl : Real.log (1-u) ≤ -u := by linarith [Real.log_le_sub_one_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hZ (pow_nonneg hp.le (W-2))).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add hp,Real.rpow_def_of_pos hp,Real.exp_le_exp,
    Nat.cast_sub hW,Nat.cast_ofNat]
  have hg : c*W/4 ≤ (W:ℝ)-2+ -W*(1-c/2) := by linarith
  have hlog : Real.log (1-u) ≤ 0 := hl.trans (neg_nonpos.mpr hu.1.le)
  linarith only [mul_le_mul_of_nonpos_left hg hlog,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ c*W/4 by positivity)]

theorem shareFactor_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {W : ℕ} (hW : 2 ≤ W) {c : ℝ} (hc : 0 < c) (hw : 8 ≤ c*W)
    {t : Ω → ℝ} (ht : Measurable t) (ht' : ∀ y,t y ∈ Icc (0:ℝ) 3)
    (hm : ∀ u ∈ Ioo (0:ℝ) 1,
      (1-u)*(∫ y, t y*Real.exp (u*W*t y) ∂μ) ≤
      (1-c/2)*growingDensityPinPartition μ W t u)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    (∫⁻ y, shareFactor W t u y ∂μ) ≤ ENNReal.ofReal (Real.exp (-(c*u/4)*W)) * μ univ := by
  by_cases hz : μ = 0
  · simp [hz]
  let : NeZero μ := ⟨hz⟩
  let Z := growingDensityPinPartition μ W t
  have hr : ∀ᵐ y ∂μ, 0 ≤ t y ∧ t y ≤ 3 := .of_forall ht'
  have hw' : 0 ≤ (W:ℝ) := Nat.cast_nonneg _
  have h0 : 0 < Z 0 := growingDensityPinPartition_pos μ hw' ht hr 0
  have h1 := (growingDensityPinPartition_ratio μ hw' (by norm_num : (0:ℝ) ≤ 3) ht hr hm u hu).2
  have he : (1-u)^(W-2)*Z u ≤ Real.exp (-(c*u/4)*W) * Z 0 := by
    have h := beta_tilt_le hW hc hw hu h1
    rw [← mul_div_assoc] at h
    exact (div_le_iff₀ h0).mp h
  have hZ0 : Z 0 = μ.real univ := by simp [Z,growingDensityPinPartition]
  have hi := integrable_growingDensityPinPartition_exp μ hw' ht hr u
  have hZi : (∫⁻ y, ENNReal.ofReal (Real.exp (u*W*t y)) ∂μ) = ENNReal.ofReal (Z u) :=
    (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ Real.exp_nonneg _)).symm
  unfold shareFactor
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hZi,
    ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hu.2.le) _)]
  refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _),hZ0,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end NHBandPoisson.DirectionRing

