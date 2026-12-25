module

public import NHBandPoisson.DelocalizedSphericalMeanCorrection
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! At the stronger delocalized bandwidth scale, the squared uniform
block-profile error is negligible after multiplying by square root
of the total dimension. -/

@[expose] public section

noncomputable section

open Filter Function
open scoped Topology

namespace NHBandPoisson

def delocalizationMassAmplitude (W L : ℕ) : ℝ :=
  Real.sqrt ((((W * L : ℕ) : ℝ)) * Real.log (((W * L : ℕ) : ℝ))) / (W : ℝ)

def delocalizedBlockMassTolerance (C : ℝ) (W L : ℕ) : ℝ :=
  Real.exp (logMassScaleWithQuadratic 1 C W L) - 1

theorem sqrtDimension_delocalizationMassAmplitude_sq (W L : ℕ) (hW : 0 < W) (hL : 0 < L) :
    let N := ((W * L : ℕ) : ℝ)
    Real.sqrt N * delocalizationMassAmplitude W L ^ 2 =
      (N * Real.sqrt N * Real.log N) / (W : ℝ) ^ 2 := by
  intro N
  have hn : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ W * L from Nat.mul_pos hW hL)
  change Real.sqrt N * (Real.sqrt (N * Real.log N) / (W : ℝ)) ^ 2 = _
  rw [div_pow, Real.sq_sqrt (mul_nonneg (zero_le_one.trans hn) (Real.log_nonneg hn)), ← mul_div_assoc]
  ring

theorem exp_sub_one_le_exp_one_mul_of_le_one {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp x - 1 ≤ (Real.exp 1 - 1) * x := by
  have h : Real.exp ((1 - x) • (0 : ℝ) + x • (1 : ℝ)) ≤
      (1 - x) • Real.exp 0 + x • Real.exp 1 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hx') hx (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  nlinarith only [h]

theorem delocalizedBlockMassTolerance_nonneg (C : ℝ) (hC : 0 ≤ C) (W L : ℕ) :
    0 ≤ delocalizedBlockMassTolerance C W L := by
  have hr : 0 ≤ delocalizationMassAmplitude W L :=
    div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  change 0 ≤ Real.exp (C * (delocalizationMassAmplitude W L + 1 * delocalizationMassAmplitude W L ^ 2)) - 1
  exact sub_nonneg.mpr (Real.one_le_exp (by positivity))

theorem tendsto_delocalizationMassAmplitude_sq_of_scaled_square
    (W L : ℕ → ℕ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 < L n)
    (hFast : Tendsto (fun n ↦ Real.sqrt (((W n * L n : ℕ) : ℝ)) *
        delocalizationMassAmplitude (W n) (L n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ delocalizationMassAmplitude (W n) (L n) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hFast
  have h₁ : (1 : ℝ) ≤ ((W n * L n : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ W n * L n from Nat.mul_pos (hW n) (hL n))
  have hR : 1 ≤ Real.sqrt (((W n * L n : ℕ) : ℝ)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h₁
  exact le_mul_of_one_le_left (sq_nonneg _) hR

theorem tendsto_delocalizedBlockScale_of_quadraticBiasScale (W L : ℕ → ℕ)
    (hL : ∀ n, 0 < L n) (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    (hFast : Tendsto (fun n ↦ Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ)) *
        delocalizationMassAmplitude (W n + 1) (L n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((W n : ℝ) + 1) ^ 2 /
      (((((W n + 1) * L n) : ℕ) : ℝ) * Real.log (((((W n + 1) * L n) : ℕ) : ℝ)))) atTop atTop := by
  let N n := (((((W n + 1) * L n) : ℕ) : ℝ))
  let r n := delocalizationMassAmplitude (W n + 1) (L n)
  have hNP n : 0 < N n := by dsimp [N]; exact_mod_cast Nat.mul_pos (Nat.succ_pos (W n)) (hL n)
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hLog := (Real.tendsto_log_atTop.comp hNr).eventually_ge_atTop 1
  have hrSq : Tendsto (fun n ↦ r n ^ 2) atTop (𝓝 0) :=
    tendsto_delocalizationMassAmplitude_sq_of_scaled_square (fun n ↦ W n + 1) L
      (fun n ↦ Nat.succ_pos _) hL hFast
  have hP : Tendsto (fun n ↦ r n ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hrSq, ?_⟩
    filter_upwards [hLog] with n hn
    change 0 < r n ^ 2
    exact sq_pos_of_pos (div_pos (Real.sqrt_pos.mpr (mul_pos (hNP n) (zero_lt_one.trans_le hn))) (by positivity))
  refine (tendsto_inv_nhdsGT_zero.comp hP).congr' ?_
  filter_upwards [hLog] with n hn
  change 1 ≤ Real.log (N n) at hn
  change (r n ^ 2)⁻¹ = _
  change ((Real.sqrt (N n * Real.log (N n)) / ((W n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ = _
  rw [div_pow, Real.sq_sqrt (mul_nonneg (hNP n).le (zero_le_one.trans hn)), inv_div, Nat.cast_add, Nat.cast_one]

theorem tendsto_delocalizedBlockMassTolerance_and_scaled_square
    (W L : ℕ → ℕ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 < L n)
    (hFast : Tendsto (fun n ↦ Real.sqrt (((W n * L n : ℕ) : ℝ)) *
        delocalizationMassAmplitude (W n) (L n) ^ 2) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun n ↦ delocalizedBlockMassTolerance C (W n) (L n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Real.sqrt (((W n * L n : ℕ) : ℝ)) *
        delocalizedBlockMassTolerance C (W n) (L n) ^ 2) atTop (𝓝 0) := by
  let r n := delocalizationMassAmplitude (W n) (L n)
  let N n := ((W n * L n : ℕ) : ℝ)
  let t n := logMassScaleWithQuadratic 1 C (W n) (L n)
  let e n := delocalizedBlockMassTolerance C (W n) (L n)
  have hr₀ n : 0 ≤ r n := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hrSq : Tendsto (fun n ↦ r n ^ 2) atTop (𝓝 0) :=
    tendsto_delocalizationMassAmplitude_sq_of_scaled_square W L hW hL hFast
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (hr₀ _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hrSq
  have ht : Tendsto t atTop (𝓝 0) := by
    have h := (hr.add hrSq).const_mul C
    rw [add_zero, mul_zero] at h
    change Tendsto (fun n ↦ C * (r n + 1 * r n ^ 2)) atTop (𝓝 0)
    simpa only [one_mul] using h
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (Real.continuous_exp.continuousAt.tendsto.comp ht).sub_const 1
    change Tendsto (fun n ↦ Real.exp (t n) - 1) atTop (𝓝 0)
    simpa only [Function.comp_def, Real.exp_zero, sub_self] using h
  refine ⟨he, ?_⟩
  let K := 2 * C * (Real.exp 1 - 1)
  have hBig : Tendsto (fun n ↦ K ^ 2 * (Real.sqrt (N n) * r n ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hFast.const_mul (K ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hBig
  filter_upwards [hr.eventually_le_const zero_lt_one, ht.eventually_le_const zero_lt_one] with n hrn htn
  have ht₀ : 0 ≤ t n := by
    change 0 ≤ C * (r n + 1 * r n ^ 2)
    exact mul_nonneg hC (add_nonneg (hr₀ n) (mul_nonneg zero_le_one (sq_nonneg _)))
  have hE₀ : 0 ≤ e n := delocalizedBlockMassTolerance_nonneg C hC _ _
  have hExp : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  have htB : t n ≤ (2 * C) * r n := by
    change C * (r n + 1 * r n ^ 2) ≤ _
    rw [one_mul, mul_comm (2 : ℝ) C, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    nlinarith [mul_nonneg (hr₀ n) (sub_nonneg.mpr hrn)]
  have heB : e n ≤ K * r n := by
    calc
      _ ≤ (Real.exp 1 - 1) * t n := exp_sub_one_le_exp_one_mul_of_le_one ht₀ htn
      _ ≤ (Real.exp 1 - 1) * ((2 * C) * r n) := mul_le_mul_of_nonneg_left htB hExp
      _ = _ := by dsimp [K]; ring
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE₀ heB 2) (Real.sqrt_nonneg (N n))
  simpa only [mul_pow, mul_left_comm (Real.sqrt (N n))] using h

end NHBandPoisson
