module

public import NHBandPoisson.RevisedRingPhysical
public import NHBandPoisson.OpenRegularSpectralMoment

/-! Integrate Appendix C at a fixed spectral parameter. The measure
contains the common factors in (C.5) and is supported on the retained
masses and forced counts. The tails are estimated separately for the
two nonnegative insertions. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} [NeZero n] {δ T H η : ℝ} {z : ℂ} {ν : Measure (Position n)}

def intensity (W : ℕ) (z : ℂ) (T η : ℝ) (ω : Position n) :=
  (physical W z T η ω).intensity

def mark (W : ℕ) (z : ℂ) (T η : ℝ) (ω : Position n) :=
  (physical W z T η ω).mark

def markPlus (W : ℕ) (z : ℂ) (T η : ℝ) (ω : Position n) :=
  (physical W z T η ω).markPlus

theorem integrated_comparison (h : Large W δ T η) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hn : W ≤ n) (hz : z ∈ bulk δ) (hg : ∀ᵐ ω ∂ν, good W z T η ω)
    (hi : Integrable (intensity W z T η) ν)
    (hm : Integrable (mark W z T η) ν)
    (hp : Integrable (markPlus W z T η) ν) :
    |(∫ ω, intensity W z T η ω ∂ν) - (∫ ω, mark W z T η ω ∂ν)/(1-‖z‖^2)| ≤
      rateConstant δ (T+10) * (η+η^3*n) * ∫ ω, markPlus W z T η ω ∂ν := by
  rw [← integral_div, ← integral_sub hi (hm.div_const _), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hi.sub (hm.div_const _)).abs (hp.const_mul _) ?_)
  exact hg.mono fun _ hω ↦ (physical_comparison h hδ hT hn hz hω).2

omit [NeZero n] in
theorem marked_cap (hW : 0 < W) (hn : 0 < n) (z : ℂ) :
    (columnRingMarked W n z).toReal ≤ 1 := by
  have ht : columnRingMarked W n z ≤ ENNReal.ofReal (1 / Real.pi) :=
    boxMarkedDensity_one_le _ hW hn z
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact div_le_self zero_le_one (by linarith [Real.pi_gt_three])

/-- Separate restricted Kac–Rice formulas at one point. The underlying
variables are exactly the masses and forced counts. The cutoff and all
three polynomial integrands are fixed by the parameters W, T, z. -/
structure TableLaw (W n : ℕ) [NeZero n] (z : ℂ) (T H : ℝ) where
  ν : Measure (Position n)
  retained : ∀ᵐ ω ∂ν, good W z T (columnEta W) ω
  spectral_int : Integrable (intensity W z T (columnEta W)) ν
  marked_int : Integrable (mark W z T (columnEta W)) ν
  plus_int : Integrable (markPlus W z T (columnEta W)) ν
  plus : (∫ ω, markPlus W z T (columnEta W) ω ∂ν) ≤ (columnRingMarked W n z).toReal
  spectral_tail : |(finiteRingDensity W n z).toReal -
    ∫ ω, intensity W z T (columnEta W) ω ∂ν| ≤ H*(W:ℝ)⁻¹^5
  marked_tail : |(∫ ω, mark W z T (columnEta W) ω ∂ν) -
    (columnRingMarked W n z).toReal| ≤ H*(W:ℝ)⁻¹^5

def comparisonConstant (δ T H : ℝ) := H + rateConstant δ (T+10) + H/δ

theorem TableLaw.compare (law : TableLaw W n z T H)
    (h : Large W δ T (columnEta W)) (hδ : 0 < δ) (hT : 0 ≤ T) (hH : 0 ≤ H)
    (hn : W ≤ n) (hz : z ∈ bulk δ) :
    |(finiteRingDensity W n z).toReal - (columnRingMarked W n z).toReal / (1-‖z‖^2)| ≤
      comparisonConstant δ T H * (columnEta W + columnEta W^3*n) := by
  have hW := zero_lt_one.trans h.width
  have hq : δ ≤ 1-‖z‖^2 := by linarith [show ‖z‖^2 ≤ 1-δ from hz]
  let E := columnEta W + columnEta W^3*n
  let U := ∫ ω, intensity W z T (columnEta W) ω ∂law.ν
  let V := (∫ ω, mark W z T (columnEta W) ω ∂law.ν)/(1-‖z‖^2)
  have he := h.pos
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast h.width.le
  have he₀ : 0 ≤ E := by unfold E; positivity
  have hi : (W:ℝ)⁻¹^5 ≤ E := by
    have hi' : (W:ℝ)⁻¹ ≤ columnEta W := by
      rw [← one_div, div_le_iff₀ (by positivity),mul_comm]
      exact h.linear
    exact (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hw)
      (by decide : (5:ℕ) ≠ 0)).trans (hi'.trans (le_add_of_nonneg_right (by positivity)))
  have ht : |(finiteRingDensity W n z).toReal - U| ≤ H*E :=
    law.spectral_tail.trans (mul_le_mul_of_nonneg_left hi hH)
  have hm : |U - V| ≤ rateConstant δ (T+10)*E :=
    (integrated_comparison h hδ hT hn hz law.retained law.spectral_int law.marked_int
      law.plus_int).trans (mul_le_of_le_one_right
        (mul_nonneg (rateConstant_pos hδ (by positivity)).le he₀)
        (law.plus.trans (marked_cap hW (hW.trans_le hn) z)))
  have hp : |V - (columnRingMarked W n z).toReal / (1-‖z‖^2)| ≤ H/δ*E := by
    unfold V
    rw [← sub_div,abs_div,abs_of_pos (hδ.trans_le hq),div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right
      (law.marked_tail.trans (mul_le_mul_of_nonneg_left hi hH)) (hδ.le.trans hq)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hH he₀) hδ hq)
  rw [comparisonConstant,add_mul,add_mul]
  exact (abs_sub_le _ V _).trans
    (add_le_add ((abs_sub_le _ U _).trans (add_le_add ht hm)) hp)

end NHBandPoisson.RevisedRing
