module

public import PeriodicBands.FractionalTailPower
public import PeriodicBands.RealEntryLaw

/-! # Equation (3.8): a fractional near-zero moment suppresses deep cuts uniformly

This conclusion controls the specified cut mechanism. It does not assert the
open fractional-moment circular-law sufficiency question.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem RealEntryLaw.smallBall_zero_lt_one (L : RealEntryLaw) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : L.law.real {x | |x| ≤ r} < 1 := by
  let E : Set ℝ := {x | |x| ≤ r}
  have hE : MeasurableSet E := measurableSet_le measurable_abs measurable_const
  have hle : L.law.real E ≤ 1 := by
    have h : L.law E ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    simpa only [Measure.real, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) h
  by_contra hnot
  have heq : L.law.real E = 1 := le_antisymm hle (le_of_not_gt hnot)
  have hzero : L.law.real Eᶜ = 0 := by rw [probReal_compl_eq_one_sub hE, heq, sub_self]
  have hAe : ∀ᵐ x ∂L.law, x ∈ E := mem_ae_iff.mpr ((measureReal_eq_zero_iff).mp hzero)
  have hInt : (∫ x, x ^ 2 ∂L.law) ≤ ∫ _x, r ^ 2 ∂L.law := by
    apply integral_mono_ae L.square_integrable (integrable_const _)
    filter_upwards [hAe] with x hx
    change |x| ≤ r at hx
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) hr0).mpr hx
  rw [L.variance, integral_const, probReal_univ, smul_eq_mul, one_mul] at hInt
  nlinarith

theorem RealEntryLaw.nearZeroTail_real_lt_one (L : RealEntryLaw) {t : ℝ} (ht : 0 < t) :
    (nearZeroTail L.law t).toReal < 1 := by
  rw [nearZeroTail_eq_smallBall L.law ht]
  exact L.smallBall_zero_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))

def crossingLabelCount (W : ℕ) : ℕ := W * (W + 1)

theorem cut_union_bound_from_tail_power (q : ℝ → ℝ) (hq0 : ∀ t, 0 ≤ q t)
    (hqMono : Antitone q) {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    {k W N : ℕ} (hW : k + 1 ≤ W) (hN : 2 * W + 1 ≤ N)
    (hTail : ∀ x : ℝ, 2 ≤ x → x * q (ρ * x) ^ k ≤ C)
    (hr : q (2 * ρ) ≤ 1) :
    (N : ℝ) * q (ρ * N / W) ^ crossingLabelCount W ≤
      (W : ℝ) * C * q (2 * ρ) ^ W := by
  have hW0 : 0 < W := by omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hNr : (2 : ℝ) * W + 1 ≤ N := by exact_mod_cast hN
  let x : ℝ := N / W
  have hx : 2 ≤ x := by
    dsimp [x]
    exact (le_div_iff₀ hWr).mpr (by linarith)
  have harg : ρ * N / W = ρ * x := by dsimp [x]; ring
  have hq : q (ρ * x) ≤ q (2 * ρ) := hqMono (by nlinarith)
  have hWW : W ≤ W * W := by simpa using Nat.mul_le_mul_left W (show 1 ≤ W by omega)
  have hSum : W + k ≤ W * (W + 1) := by nlinarith
  have hRem : W ≤ crossingLabelCount W - k := by dsimp [crossingLabelCount]; omega
  have hkN : k ≤ crossingLabelCount W := by dsimp [crossingLabelCount]; nlinarith
  have hSplit : q (ρ * x) ^ crossingLabelCount W = q (ρ * x) ^ k *
      q (ρ * x) ^ (crossingLabelCount W - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkN]
  have hNx : (N : ℝ) = (W : ℝ) * x := by dsimp [x]; field_simp
  rw [harg, hSplit, hNx]
  calc
    _ = ((W : ℝ) * (x * q (ρ * x) ^ k)) * q (ρ * x) ^ (crossingLabelCount W - k) := by ring
    _ ≤ ((W : ℝ) * C) * q (2 * ρ) ^ (crossingLabelCount W - k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hTail x hx) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (hq0 _) hq _) (pow_nonneg (hq0 _) _)
        (mul_nonneg (Nat.cast_nonneg _) hC)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hq0 _) hr hRem)
      (mul_nonneg (Nat.cast_nonneg _) hC)

theorem fractional_moment_deep_cut_union_bound_vanishes (L : RealEntryLaw)
    (hMoment : HasSomeNearZeroMoment L.law) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ W : ℕ in atTop, ∀ N : ℕ, 2 * W + 1 ≤ N →
      (N : ℝ) * (nearZeroTail L.law (ρ * N / W)).toReal ^ crossingLabelCount W < ε := by
  obtain ⟨α, hα, hfin⟩ := hMoment
  obtain ⟨k, hk, C, hC, hTail⟩ := fractional_moment_tail_power_bound L.law hα hfin hρ
  let q : ℝ → ℝ := fun t => (nearZeroTail L.law t).toReal
  have hr0 : 0 ≤ q (2 * ρ) := ENNReal.toReal_nonneg
  have hr1 : q (2 * ρ) < 1 := L.nearZeroTail_real_lt_one (by linarith)
  have hlim : Tendsto (fun W : ℕ => (W : ℝ) * q (2 * ρ) ^ W) atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  have hlimC := hlim.const_mul C
  simp only [mul_zero] at hlimC
  intro ε hε
  filter_upwards [eventually_ge_atTop (k + 1), (tendsto_order.mp hlimC).2 ε hε] with W hW hSmall
  intro N hN
  have hB := cut_union_bound_from_tail_power q (nearZeroTail_real_nonneg L.law)
    (nearZeroTail_real_antitone L.law) hρ hC hW hN hTail hr1.le
  have hEq : (W : ℝ) * C * q (2 * ρ) ^ W = C * ((W : ℝ) * q (2 * ρ) ^ W) := by ring
  exact lt_of_le_of_lt (hB.trans_eq hEq) hSmall

end PeriodicBands
