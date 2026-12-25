module

public import NHBandPoisson.CrossoverSpatialPinEnergy
public import NHBandPoisson.GinibrePhysicalSchurMixedCost
public import NHBandPoisson.GinibrePhysicalSchurGaussianBound
public import NHBandPoisson.GinibrePhysicalGradeZeroMeasurable

/-! The shifted pin weight still absorbs the special determinant
envelope and gives a uniform triangular-source cutoff. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ
local notation "X" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)
local notation "P" => FlagLowerEntry (k + 1)

set_option maxHeartbeats 3600000 in
theorem lintegral_ginibrePhysicalSpatialSchurEnergyTail_le_of_envelope (hL : 3 ≤ l + 1)
    (x : X) {b W K : ℝ} (hb : 0 < b) (hB : ∀ i, ‖ginibreFramePhysicalPrefix x i‖ ≤ b)
    (hW : 0 < W) (z : F → ℂ) (a : J → ℂ) (ha : ∀ i, ‖a i‖ ≤ K)
    (ε : ℝ) (hScale : W * (l + 1 : ℝ) * ε ^ 2 = 1)
    (f : (P → ℂ) → ℂ) {C K₀ : ℝ} (hC : 0 ≤ C) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let T (t : P → ℂ) := schurFlagUpperOfSpectral z t
    let X₀ (t : P → ℂ) := W * ginibreRingPhysicalSchurCost x (T t)
    let X₁ (t : P → ℂ) := W * ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V
      (fun i => T t - ((ε : ℂ) * a i) • (1 : M))
    (∀ t, ‖f t‖ ≤ C * Real.exp (K₀ + X₁ t / 8)) →
    ∀ r : ℝ,
      (ENNReal.ofReal (((l + 1 : ℝ) * W) / Real.pi)) ^ Fintype.card P *
        (∫⁻ t in {t : P → ℂ | r ≤ X₀ t}, ENNReal.ofReal (Real.exp (-X₁ t) * ‖f t‖)) ≤
      ENNReal.ofReal (C * Real.exp (K₀ + (21 / 2) * (k + 1 : ℝ) * K ^ 2 - r / 5) *
        (2 * b ^ 2) ^ Fintype.card P) := by
  intro V T X₀ X₁ hF r
  have hε : (ε : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro he
    simp [he] at hScale
  have hCov (i : J) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL (ginibreFramePhysicalPrefix x)
      (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l) i
  have hCompare (t : P → ℂ) : X₀ t ≤ (5 / 4) * X₁ t + 15 * (k + 1 : ℝ) * K ^ 2 := by
    let A : M := (ε : ℂ)⁻¹ • T t
    have hεA : (ε : ℂ) • A = T t := by
      rw [show A = (ε : ℂ)⁻¹ • T t from rfl, smul_smul, mul_inv_cancel₀ hε, one_smul]
    have hShift (i : J) : (ε : ℂ) • (A - a i • (1 : M)) = T t - ((ε : ℂ) * a i) • (1 : M) := by
      rw [smul_sub, hεA, smul_smul]
    have h := ginibreRingSpatialPinEnergy_unshifted_le V A a ε W hW.le hScale hCov
      (η := 1 / 4) (by norm_num) ha
    dsimp only at h
    simp_rw [hεA, hShift] at h
    have hFixed : ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (fun _ => T t) =
        ginibreRingPhysicalSchurCost x (T t) := (ginibreRingPhysicalSchurCost_eq_flagMeanCost hL x (T t)).symm
    rw [hFixed] at h
    change X₀ t ≤ (1 + 1 / 4) * X₁ t + (1 + (1 / 4 : ℝ)⁻¹) * (3 * (k + 1 : ℝ) * K ^ 2) at h
    norm_num at h
    linarith only [h]
  let E := {t : P → ℂ | r ≤ X₀ t}
  let C₀ := C * Real.exp (K₀ + (21 / 2) * (k + 1 : ℝ) * K ^ 2 - r / 5)
  have hC₀ : 0 ≤ C₀ := mul_nonneg hC (Real.exp_nonneg _)
  let q (t : P → ℂ) := Real.exp (-X₀ t / 2)
  have hPoint (t : P → ℂ) (ht : t ∈ E) : Real.exp (-X₁ t) * ‖f t‖ ≤ C₀ * q t := by
    have hComp := hCompare t
    change r ≤ X₀ t at ht
    have hExp : -X₁ t + (K₀ + X₁ t / 8) ≤ K₀ + (21 / 2) * (k + 1 : ℝ) * K ^ 2 - r / 5 + -X₀ t / 2 := by
      linarith only [hComp, ht]
    refine (mul_le_mul_of_nonneg_left (hF t) (Real.exp_nonneg _)).trans ?_
    unfold C₀ q
    rw [mul_left_comm (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hC
  have hE : MeasurableSet E := by
    have hT : Measurable T := continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id)
    exact measurableSet_le measurable_const
      ((measurable_ginibreRingPhysicalSchurCost.comp (measurable_const.prodMk hT)).const_mul _)
  have hI : (∫⁻ t in E, ENNReal.ofReal (Real.exp (-X₁ t) * ‖f t‖)) ≤
      ENNReal.ofReal C₀ * (∫⁻ t, ENNReal.ofReal (q t)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    filter_upwards [ae_restrict_mem hE] with t ht
    rw [← ENNReal.ofReal_mul hC₀]
    exact ENNReal.ofReal_le_ofReal (hPoint t ht)
  let N := (l + 1 : ℝ) * W
  let N₀ := ENNReal.ofReal (N / Real.pi) ^ Fintype.card P
  have hN : 0 < N := by unfold N; positivity
  have hDivide : N / (l + 1 : ℝ) = W := by unfold N; field_simp
  have hG := lintegral_ginibreRingPhysicalSchurGaussian_le x z hN hb hB
  rw [hDivide] at hG
  change N₀ * (∫⁻ t in E, _) ≤ ENNReal.ofReal (C₀ * (2 * b ^ 2) ^ Fintype.card P)
  refine (mul_le_mul' le_rfl hI).trans ?_
  rw [mul_left_comm, ENNReal.ofReal_mul hC₀]
  exact mul_le_mul' le_rfl (by simpa only [q, X₀, T, neg_mul] using hG)

end NHBandPoisson
