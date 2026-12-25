module

public import NHBandPoisson.RevisedCoreShiftRatio

/-! Averaging over a shifted row. The exceptional set only pays for
the extra moment there. The first-moment estimate is unaffected when
the observation in the denominator is the refreshed window. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {m N : ℕ} {I J Ω : Type*} [Fintype I] [Fintype J] {p : Fin m}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def revisedCorePayment (W : ℕ) (f : Ω → ℝ) (U : Set Ω) (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (f x) + U.indicator
    (fun y ↦ ENNReal.ofReal ((W:ℝ)^2 + (f y)^(3/2:ℝ))) x

theorem measurable_revisedCorePayment (W : ℕ) {f : Ω → ℝ} {U : Set Ω}
    (hf : Measurable f) (hU : MeasurableSet U) : Measurable (revisedCorePayment W f U) :=
  hf.ennreal_ofReal.add
    ((measurable_const.add (hf.pow_const (3/2:ℝ))).ennreal_ofReal.indicator hU)

theorem revisedCore_half_average {S : Set Ω} (hS : MeasurableSet S)
    (hp : μ S ≤ ENNReal.ofReal (1/2))
    (f : Ω → ℝ≥0∞) {a C : ℝ} (_hC : 0 < C)
    (h : ∀ᵐ x ∂μ, x ∉ S → ENNReal.ofReal a ≤ ENNReal.ofReal C * f x) :
    ENNReal.ofReal a ≤ ENNReal.ofReal (2*C) * ∫⁻ x, f x ∂μ := by
  have hhalf : ENNReal.ofReal (1/2) ≤ μ Sᶜ := by
    rw [prob_compl_eq_one_sub hS]
    refine le_trans ?_ (tsub_le_tsub_left hp 1)
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc
    _ = ENNReal.ofReal 2 * (ENNReal.ofReal a * ENNReal.ofReal (1/2)) := by
      rw [mul_left_comm,← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal a * μ Sᶜ) := by gcongr
    _ ≤ _ := by
      rw [← lintegral_indicator_const hS.compl,ENNReal.ofReal_mul (by norm_num),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ zero_le
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      by_cases hs : x ∈ Sᶜ
      · rw [indicator_of_mem hs]
        exact hx hs
      · rw [indicator_of_notMem hs]
        exact zero_le

set_option maxHeartbeats 800000 in
theorem revisedCore_shift_mean (hW : 0 < W) (hm : 4 ≤ m)
    (hw : W ≤ m+1) (hm' : m ≤ 2*W) (hN : 0 < N)
    (hp : revisedCorePrice N ≤ ENNReal.ofReal (1/16384))
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    {Z : Ω → DirectionArray p} (hZ : MeasurePreserving Z μ (directionArrayLaw p))
    {M : DirectionArray p} {b : Fin m → ℝ} (hs : DirectionSpectrum W M b)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 3)
    (A : Matrix I (Fin m) ℂ) (B : Matrix J (Fin m) ℂ)
    (U : Set Ω) (f : Ω → ℝ)
    (hf : ∀ᵐ x ∂μ, let v := directionNull (Z x+M)
      0 < directionTotal (B *ᵥ v) ∧
      f x = Real.sqrt (directionTotal (A *ᵥ v)) / Real.sqrt (directionTotal (B *ᵥ v)))
    (K : Set Ω) (hK : MeasurableSet K) (hK' : μ K ≤ ENNReal.ofReal (1/4))
    (hu : ∀ᵐ x ∂μ, x ∉ K → x ∉ U → let v := directionNull (Z x+M)
      directionAverage b v ≤ 1-c ∨ W * directionTotal (B *ᵥ v) ≤
        revisedCoreHigh N c * matrixSquareMass B * directionTotal v) :
    0 < matrixSquareMass B ∧
    ENNReal.ofReal (Real.sqrt (matrixSquareMass A) / Real.sqrt (matrixSquareMass B)) ≤
      ENNReal.ofReal (2*revisedCoreShiftCost N c) * ∫⁻ x, revisedCorePayment W f U x ∂μ := by
  let v (x) := directionNull (Z x+M)
  let H := revisedCoreHigh N c
  let S := {x | v x ∈ revisedCoreSmallImage N A}
  let T := {x | v x ∈ revisedCoreLargeImage W c H b B}
  have hB : 0 < matrixSquareMass B := by
    obtain ⟨x,hx⟩ := hf.exists
    have hv : 0 < directionTotal (v x) := directionTotal_pos_point _
    exact pos_of_mul_pos_left (hx.1.trans_le (revisedCore_matrix_total_le B (v x))) hv.le
  have hS : μ S ≤ ENNReal.ofReal (1/16384) := by
    unfold S v
    rw [revisedCoreNull_preserving hZ _ (measurable_revisedCoreSmallImage _ _)]
    exact (hs.revisedCore_price_small hm (by omega) hN hb A).trans hp
  have hT : μ T ≤ ENNReal.ofReal (1/16384) := by
    unfold T v
    rw [revisedCoreNull_preserving hZ _ (measurable_revisedCoreLargeImage _ _ _ _ _)]
    exact (hs.revisedCore_price_large hw hN (fun j ↦ (hb j).1) B hc hc').trans hp
  have hv : Measurable v := (measurable_directionNull _).comp (((continuous_id.add (continuous_const (y:=M))).measurable).comp hZ.measurable)
  have hST : MeasurableSet (S ∪ T) :=
    (hv (measurable_revisedCoreSmallImage _ _)).union
      (hv (measurable_revisedCoreLargeImage _ _ _ _ _))
  have hSTK : μ ((S ∪ T) ∪ K) ≤ ENNReal.ofReal (1/2) := by
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le S T).trans (add_le_add hS hT)) hK').trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨hB,revisedCore_half_average (hST.union hK) hSTK
    _ (revisedCoreShiftCost_pos hN hc hc') ?_⟩
  filter_upwards [hf,hu] with x hx hx'
  intro hstk
  have hst : x ∉ S ∪ T := fun h ↦ hstk (.inl h)
  have hk : x ∉ K := fun h ↦ hstk (.inr h)
  classical
  have hA : v x ∉ revisedCoreSmallImage N A := fun hh ↦ hst (.inl hh)
  have he : x ∉ U → W * directionTotal (B *ᵥ v x) ≤
      H * matrixSquareMass B * directionTotal (v x) := by
    intro hu'
    rcases hx' hk hu' with he|he
    · exact le_of_not_gt fun hh ↦ hst (.inr ⟨he,hh⟩)
    · exact he
  have h := revisedCore_shift_ratio hm' hW hN hc hc' A B hB (v x) (directionTotal_pos_point _)
    hx.1 hA (x ∈ U) he
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (revisedCoreShiftCost_pos hN hc hc').le]
  have hh : f x = Real.sqrt (directionTotal (A *ᵥ v x)) / Real.sqrt (directionTotal (B *ᵥ v x)) :=
    hx.2
  have hfx : 0 ≤ f x := by rw [hh]; positivity
  rw [← hh]
  by_cases hxu : x ∈ U
  · rw [ite_eq_left hxu,ENNReal.ofReal_add hfx (by positivity),revisedCorePayment,indicator_of_mem hxu]
  · rw [ite_eq_right hxu,add_zero,revisedCorePayment,indicator_of_notMem hxu,add_zero]

end NHBandPoisson

