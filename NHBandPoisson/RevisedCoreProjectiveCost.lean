module

public import NHBandPoisson.RevisedCoreProjectiveBounds

/-! Constants and the two deterministic comparisons used when an
endpoint is changed from centered to shifted Gaussian rows. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {m W N : ℕ} {I J : Type*} [Fintype I] [Fintype J] {p : Fin m}
local notation "V" => (Fin m → ℂ)

def revisedCorePrice (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((16*revisedCoreMoveCost + 1)/N)

def revisedCoreLow (N : ℕ) := revisedCoreLevelSize N ^ 2 / 4

def revisedCoreHigh (N : ℕ) (c : ℝ) := 3*directionBound c*N

def revisedCoreLoss (N : ℕ) (c : ℝ) := revisedCoreLow N ^ 2 / revisedCoreHigh N c ^ 2

theorem revisedCoreLow_pos (hN : 0 < N) : 0 < revisedCoreLow N := by
  unfold revisedCoreLow revisedCoreLevelSize
  positivity

theorem revisedCoreHigh_ge (hN : 0 < N) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    2 ≤ revisedCoreHigh N c := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h : 16 ≤ directionBound c := by
    rw [directionBound,le_div_iff₀ (by positivity)]
    nlinarith
  unfold revisedCoreHigh
  nlinarith

theorem revisedCoreLoss_pos (hN : 0 < N) {c : ℝ} (hc : 0 < c) :
    0 < revisedCoreLoss N c := by
  have := revisedCoreLow_pos hN
  unfold revisedCoreLoss revisedCoreHigh directionBound
  positivity

theorem DirectionSpectrum.revisedCore_price_small {M : DirectionArray p} {b : Fin m → ℝ}
    (h : DirectionSpectrum W M b) (hm : 4 ≤ m) (hW : W ≤ 2*m) (hN : 0 < N)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 3) (A : Matrix I (Fin m) ℂ) :
    directionArrayLaw p {Z | directionNull (Z+M) ∈ revisedCoreSmallImage N A} ≤
      revisedCorePrice N := by
  have hk := revisedCoreMoveCost_pos
  apply (ENNReal.mul_le_mul_iff_right (by positivity : (N:ℝ≥0∞) ≠ 0) (by simp)).mp
  refine (h.revisedCore_small hm hW hN hb A).trans ?_
  rw [revisedCorePrice,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

theorem DirectionSpectrum.revisedCore_price_large {M : DirectionArray p} {b : Fin m → ℝ}
    (h : DirectionSpectrum W M b) (hw : W ≤ m+1) (hN : 0 < N) (hb : ∀ i, 0 ≤ b i)
    (A : Matrix I (Fin m) ℂ) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    directionArrayLaw p {Z | directionNull (Z+M) ∈
      revisedCoreLargeImage W c (revisedCoreHigh N c) b A} ≤ revisedCorePrice N := by
  have hH : 0 < revisedCoreHigh N c := by linarith [revisedCoreHigh_ge hN hc hc']
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hH).ne' ENNReal.ofReal_ne_top).mp
  refine (h.revisedCore_large hw hb A hc hc' hH).trans ?_
  rw [revisedCorePrice,← ENNReal.ofReal_mul hH.le,revisedCoreHigh,mul_assoc,
    mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  apply ENNReal.ofReal_le_ofReal
  have hk := revisedCoreMoveCost_pos
  exact le_mul_of_one_le_right (by unfold directionBound; positivity) (by linarith)

theorem revisedCore_not_small (hm : m ≤ 2*W) (A : Matrix I (Fin m) ℂ)
    (v : V) (hv : v ∉ revisedCoreSmallImage N A) :
    revisedCoreLow N * matrixSquareMass A * directionTotal v ≤ W * directionTotal (A *ᵥ v) := by
  have hh : (m:ℝ) ≤ 2*W := by exact_mod_cast hm
  have hn : 0 ≤ directionTotal (A *ᵥ v) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change ¬ (2*m:ℝ) * directionTotal (A *ᵥ v) < _ at hv
  unfold revisedCoreLow
  linarith [mul_le_mul_of_nonneg_right hh hn]

def revisedCoreRatioTest (A : Matrix I (Fin m) ℂ) (B : Matrix J (Fin m) ℂ) (t : ℝ) :=
  {v : V | t * directionTotal (B *ᵥ v) < directionTotal (A *ᵥ v)}

theorem measurable_revisedCoreRatioTest (A : Matrix I (Fin m) ℂ)
    (B : Matrix J (Fin m) ℂ) (t : ℝ) : MeasurableSet (revisedCoreRatioTest A B t) := by
  unfold revisedCoreRatioTest directionTotal
  apply measurableSet_lt <;> fun_prop

theorem revisedCoreRatioTest_low (hW : 0 < W) (hm : m ≤ 2*W)
    (A : Matrix I (Fin m) ℂ) (B : Matrix J (Fin m) ℂ)
    {c t : ℝ} (hc' : c ≤ 1) (ht : 0 ≤ t)
    (h : revisedCoreHigh N c * matrixSquareMass A ≤ t * (revisedCoreLow N * matrixSquareMass B))
    (v : V) (hv : v ∈ revisedCoreRatioTest A B t)
    (hl : v ∉ revisedCoreSmallImage N B)
    (hh : v ∉ revisedCoreLargeImage W c (revisedCoreHigh N c) 0 A) : False := by
  have h₁ := revisedCore_not_small hm B v hl
  have h₂ : W * directionTotal (A *ᵥ v) ≤ revisedCoreHigh N c * matrixSquareMass A * directionTotal v :=
    le_of_not_gt fun h' ↦ hh ⟨by simp [directionAverage,sub_nonneg.mpr hc'],h'⟩
  have hn : 0 ≤ directionTotal v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h₃ := mul_lt_mul_of_pos_left hv (by positivity : (0:ℝ)<W)
  linarith [mul_le_mul_of_nonneg_right h hn,mul_le_mul_of_nonneg_left h₁ ht]

theorem revisedCoreRatioTest_high (hW : 0 < W) (hm : m ≤ 2*W)
    (A : Matrix I (Fin m) ℂ) (B : Matrix J (Fin m) ℂ)
    {c t : ℝ} (ht : 0 ≤ t)
    (hL : 0 < revisedCoreLow N) (hH : 0 < revisedCoreHigh N c)
    (h : t * (revisedCoreLow N * matrixSquareMass B) < revisedCoreHigh N c * matrixSquareMass A)
    (v : V) (hv : 0 < directionTotal v) (hl : v ∉ revisedCoreSmallImage N A)
    (hh : W * directionTotal (B *ᵥ v) ≤ revisedCoreHigh N c * matrixSquareMass B * directionTotal v) :
    v ∈ revisedCoreRatioTest A B (revisedCoreLoss N c * t) := by
  let H := revisedCoreHigh N c
  let L := revisedCoreLow N
  have h₁ := revisedCore_not_small hm A v hl
  have h₂ : L^2/H^2 * t * (H * matrixSquareMass B) < L * matrixSquareMass A := by
    change 0 < H at hH
    change 0 < L at hL
    change t * (L * matrixSquareMass B) < H * matrixSquareMass A at h
    calc
      _ = L/H * (t * (L * matrixSquareMass B)) := by field_simp
      _ < L/H * (H * matrixSquareMass A) := mul_lt_mul_of_pos_left h (by positivity)
      _ = _ := by field_simp
  change L^2/H^2 * t * directionTotal (B *ᵥ v) < directionTotal (A *ᵥ v)
  apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<W)).mp
  rw [mul_left_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right h₂ hv).trans_le h₁

end NHBandPoisson
