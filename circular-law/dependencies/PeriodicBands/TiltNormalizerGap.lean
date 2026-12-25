module

public import PeriodicBands.TiltedBandWeights
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fin.Rev

/-! # A uniform energy gap without a Riemann-sum limit

Pairing the signed steps and using `cosh x ≥ 1 + x²/2` gives
`(2W+1)/Z_W ≤ 3/11 < 1/2` at every positive width. The obstruction
only needs this uniform strict gap, rather than the precise limit (3.4).
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem cosh_quadratic_lower (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum (Finset.range 2)
    (fun i _ => div_nonneg (Even.pow_nonneg (even_two_mul i) x) (Nat.cast_nonneg _))
  rw [(Real.hasSum_cosh x).tsum_eq] at h
  simpa [Finset.sum_range_succ, Nat.factorial] using h

theorem sum_range_real_linear (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_real_square (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) = (n : ℝ) * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem signedStep_square_sum (W : ℕ) :
    (∑ k : BandStep W, signedStep W k ^ 2) = (2 * W + 1 : ℝ) * W * (W + 1) / 3 := by
  have hexpand (k : ℕ) : ((k : ℝ) - W) ^ 2 = (k : ℝ) ^ 2 - (2 * W : ℝ) * k + (W : ℝ) ^ 2 := by ring
  change (∑ k : Fin (2 * W + 1), ((k.val : ℝ) - W) ^ 2) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) - W) ^ 2)]
  simp only [hexpand, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [sum_range_real_square, sum_range_real_linear]
  push_cast
  ring

theorem signedStep_reverse (W : ℕ) (k : BandStep W) : signedStep W k.rev = -signedStep W k := by
  have hk : k.val + 1 ≤ 2 * W + 1 := k.isLt
  simp only [signedStep, Fin.val_rev, Nat.cast_sub hk]
  push_cast
  ring

theorem tiltedBandNormalizer_eq_cosh_sum (W : ℕ) :
    tiltedBandNormalizer W = ∑ k : BandStep W, Real.cosh (4 * signedStep W k / W) := by
  have hneg : (∑ k : BandStep W, Real.exp (-(4 * signedStep W k / W))) = tiltedBandNormalizer W := by
    calc
      _ = ∑ k : BandStep W, Real.exp (4 * signedStep W k.rev / W) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [signedStep_reverse]
        congr 1
        ring
      _ = _ := Equiv.sum_comp Fin.revPerm (fun k : BandStep W => Real.exp (4 * signedStep W k / W))
  simp only [Real.cosh_eq, ← Finset.sum_div, Finset.sum_add_distrib, hneg]
  change tiltedBandNormalizer W = (tiltedBandNormalizer W + tiltedBandNormalizer W) / 2
  ring

def tiltEnergyRatio (W : ℕ) : ℝ := (2 * W + 1 : ℝ) / tiltedBandNormalizer W

theorem tiltedBandNormalizer_quadratic_lower {W : ℕ} (hW : 0 < W) :
    (11 / 3 : ℝ) * (2 * W + 1) ≤ tiltedBandNormalizer W := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hsum := Finset.sum_le_sum (fun (k : BandStep W) (_ : k ∈ Finset.univ) =>
    cosh_quadratic_lower (4 * signedStep W k / W))
  have hEach (k : BandStep W) : (4 * signedStep W k / W) ^ 2 / 2 =
      (8 / (W : ℝ) ^ 2) * signedStep W k ^ 2 := by ring
  simp only [hEach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, ← Finset.mul_sum,
    signedStep_square_sum, ← tiltedBandNormalizer_eq_cosh_sum] at hsum
  have hcalc : (2 * W + 1 : ℝ) + 8 / (W : ℝ) ^ 2 * ((2 * W + 1) * W * (W + 1) / 3) =
      (11 / 3 : ℝ) * (2 * W + 1) + 8 * (2 * W + 1) / (3 * W) := by
    field_simp
    ring
  rw [hcalc] at hsum
  have hpos : 0 ≤ 8 * (2 * W + 1 : ℝ) / (3 * W) := by positivity
  linarith

theorem tiltEnergyRatio_uniform_gap {W : ℕ} (hW : 0 < W) :
    0 < tiltEnergyRatio W ∧ tiltEnergyRatio W ≤ 3 / 11 ∧ tiltEnergyRatio W < 1 / 2 := by
  have hZ := tiltedBandNormalizer_pos W
  have hL := tiltedBandNormalizer_quadratic_lower hW
  have hle : tiltEnergyRatio W ≤ 3 / 11 := by
    apply (div_le_iff₀ hZ).mpr
    nlinarith
  exact ⟨div_pos (by positivity) hZ, hle, lt_of_le_of_lt hle (by norm_num)⟩

end PeriodicBands
