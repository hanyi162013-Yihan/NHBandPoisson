module

public import EllipticLaw.Section4.EntryLaw

/-! # The fixed-comparability exponential tilt in Theorem 1.3 -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

abbrev BandStep (W : ℕ) := Fin (2 * W + 1)

def signedStep (W : ℕ) (k : BandStep W) : ℝ := (k.val : ℝ) - W

def tiltedBandNormalizer (W : ℕ) : ℝ :=
  ∑ k : BandStep W, Real.exp (4 * signedStep W k / W)

def tiltedBandWeight (W : ℕ) (k : BandStep W) : ℝ :=
  Real.exp (4 * signedStep W k / W) / tiltedBandNormalizer W

theorem tiltedBandNormalizer_pos (W : ℕ) : 0 < tiltedBandNormalizer W := by
  apply Finset.sum_pos
  · intro k hk; exact Real.exp_pos _
  · exact Finset.univ_nonempty

theorem tiltedBandWeight_pos (W : ℕ) (k : BandStep W) : 0 < tiltedBandWeight W k :=
  div_pos (Real.exp_pos _) (tiltedBandNormalizer_pos W)

theorem tiltedBandWeight_sum (W : ℕ) : (∑ k : BandStep W, tiltedBandWeight W k) = 1 := by
  simp only [tiltedBandWeight, ← Finset.sum_div]
  exact div_self (tiltedBandNormalizer_pos W).ne'

theorem signedStep_bounds (W : ℕ) (k : BandStep W) :
    -(W : ℝ) ≤ signedStep W k ∧ signedStep W k ≤ W := by
  have hk : k.val ≤ 2 * W := by omega
  have hk' : (k.val : ℝ) ≤ 2 * W := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  constructor <;> dsimp [signedStep] <;> linarith

theorem tiltedBand_raw_bounds {W : ℕ} (hW : 0 < W) (k : BandStep W) :
    Real.exp (-4) ≤ Real.exp (4 * signedStep W k / W) ∧
      Real.exp (4 * signedStep W k / W) ≤ Real.exp 4 := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hb := signedStep_bounds W k
  constructor
  · apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hWr).mpr
    nlinarith
  · apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hWr).mpr
    nlinarith

theorem tiltedBandNormalizer_bounds {W : ℕ} (hW : 0 < W) :
    (2 * W + 1 : ℝ) * Real.exp (-4) ≤ tiltedBandNormalizer W ∧
      tiltedBandNormalizer W ≤ (2 * W + 1 : ℝ) * Real.exp 4 := by
  constructor
  · calc
      _ = ∑ _k : BandStep W, Real.exp (-4) := by simp [BandStep]
      _ ≤ _ := Finset.sum_le_sum (fun k _ => (tiltedBand_raw_bounds hW k).1)
  · calc
      _ ≤ ∑ _k : BandStep W, Real.exp 4 :=
        Finset.sum_le_sum (fun k _ => (tiltedBand_raw_bounds hW k).2)
      _ = _ := by simp [BandStep]

theorem tiltedBandWeight_comparable {W : ℕ} (hW : 0 < W) (k : BandStep W) :
    Real.exp (-8) / (2 * W + 1) ≤ tiltedBandWeight W k ∧
      tiltedBandWeight W k ≤ Real.exp 8 / (2 * W + 1) := by
  have hb : (0 : ℝ) < 2 * W + 1 := by positivity
  have hN := tiltedBandNormalizer_bounds hW
  have hRaw := tiltedBand_raw_bounds hW k
  have hRatio : Real.exp (-4) / Real.exp 4 = Real.exp (-8) := by
    rw [← Real.exp_sub]; norm_num
  have hRatio' : Real.exp 4 / Real.exp (-4) = Real.exp 8 := by
    rw [← Real.exp_sub]; norm_num
  constructor
  · calc
      _ = Real.exp (-4) / ((2 * W + 1) * Real.exp 4) := by rw [div_mul_eq_div_div, div_right_comm, hRatio]
      _ ≤ _ := div_le_div₀ (by positivity) hRaw.1 (tiltedBandNormalizer_pos W) hN.2
  · calc
      _ ≤ Real.exp 4 / ((2 * W + 1) * Real.exp (-4)) :=
        div_le_div₀ (Real.exp_pos _).le hRaw.2 (by positivity) hN.1
      _ = _ := by rw [div_mul_eq_div_div, div_right_comm, hRatio']

end PeriodicBands
