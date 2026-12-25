module

public import NHBandPoisson.CrossoverFrameWickSumReadout
public import NHBandPoisson.CrossoverFiniteRangeChannelWickCLT

/-! The positive Wick cubic with the full cyclic filter admits
fixed-coefficient finite-lag Gaussian approximations in mean square. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ProbabilityTheory

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "μ[" k "," L "]" => Measure.pi (fun _ : Fin L × K[k] ↦ gaussianReal 0 1)

def crossoverNormalizedFrameWickSum {k L : ℕ} (q : ℝ) (w : ℕ → ℝ) (m : ℕ)
    (x : Fin L × K[k] → ℝ) : ℝ :=
  (Real.sqrt L)⁻¹ * crossoverFrameInnovationWickSumOn q (Finset.range m) w Finset.univ x

theorem memLp_crossoverNormalizedFrameWickSum {k L : ℕ} (q : ℝ) (w : ℕ → ℝ) (m : ℕ) :
    MemLp (crossoverNormalizedFrameWickSum (k := k) (L := L) q w m) 2 μ[k,L] := by
  classical
  have h : crossoverNormalizedChannelWickSumOn (L := L) (crossoverCubicWickTerms k (Finset.range m))
      crossoverCubicWickLag crossoverCubicWickLabel (crossoverCubicWickCoefficient q w) Finset.univ =
      crossoverNormalizedFrameWickSum q w m :=
    funext (crossoverNormalizedChannelWickSumOn_frame q (Finset.range m) w Finset.univ)
  rw [← h]
  exact memLp_crossoverNormalizedChannelWickSumOn _ _ _ _ _

set_option maxHeartbeats 8000000 in
theorem exists_crossoverFrameWick_frozenLag_sq_error (k : ℕ)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1 - δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 - δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    let w n := crossoverScalarARWeight (q n) (L n)
    let X n := crossoverNormalizedFrameWickSum (k := k) (L := L n) (q n) (w n) (L n)
    let Z m n := crossoverNormalizedFrameWickSum (k := k) (L := L n) q₀ (crossoverScalarInfiniteARWeight q₀) m
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ m, ∀ᶠ n in atTop, (∫ x, (X n x - Z m n x)^2 ∂μ[k,L n]) ≤ ε m := by
  intro w X Z
  classical
  let w₀ := crossoverScalarInfiniteARWeight q₀
  let b := 1-δ/2
  let Y (m n : ℕ) := crossoverNormalizedFrameWickSum (k := k) (L := L n) (q n) (w n) m
  obtain ⟨C, hC, hBound⟩ := exists_integral_sq_crossoverFrameInnovationWickSum_truncate_le k hδ hδ'
  have hb : 0 < b := by unfold b; linarith
  have hb' : b < 1 := by unfold b; linarith
  let B (m : ℕ) := crossoverCubicWickTerms k (Finset.range m)
  let c (n : ℕ) := crossoverCubicWickCoefficient (k := k) (q n) (w n)
  let c₀ := crossoverCubicWickCoefficient (k := k) q₀ w₀
  have hc (a : CrossoverCubicWickTerm k) : Tendsto (fun n ↦ c n a) atTop (𝓝 (c₀ a)) :=
    tendsto_crossoverCubicWickCoefficient a hδ hδ' h₀ h₀' q hq hBulk L hL
  let E (m n : ℕ) := 18 * (∑ a ∈ B m, |c n a - c₀ a|)^2
  have hE (m : ℕ) : Tendsto (E m) atTop (𝓝 0) := by
    have h := ((tendsto_finsetSum (B m) fun a _ ↦ ((hc a).sub_const (c₀ a)).abs).pow 2).const_mul (18:ℝ)
    simpa only [sub_self, abs_zero, Finset.sum_const_zero, zero_pow (by decide : (2:ℕ)≠0), mul_zero] using h
  let ε (m : ℕ) := 2*C*b^(2*m) + 2*b^m
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb'
    have h' := ((h.pow 2).const_mul (2*C)).add (h.const_mul 2)
    simpa only [ε, ← pow_mul, Nat.mul_comm _ 2, zero_pow (by decide : (2:ℕ)≠0), mul_zero, zero_add] using h'
  refine ⟨ε, hε, fun m ↦ ?_⟩
  filter_upwards [hBulk, hL.eventually_ge_atTop m, hL.eventually_gt_atTop 0,
    (hE m).eventually_lt_const (pow_pos hb m)] with n hB hLm hLn hEn
  have hXY : (∫ x, (X n x - Y m n x)^2 ∂μ[k,L n]) ≤ C*b^(2*m) := by
    simp only [X, Y, crossoverNormalizedFrameWickSum, ← mul_sub]
    exact hBound hB.1 hB.2 hLn hLm
  have hYZ : (∫ x, (Y m n x - Z m n x)^2 ∂μ[k,L n]) ≤ E m n := by
    have hEq (x : Fin (L n) × K[k] → ℝ) : Y m n x - Z m n x =
        crossoverNormalizedChannelWickSumOn (B m) crossoverCubicWickLag crossoverCubicWickLabel
          (fun a ↦ c n a - c₀ a) Finset.univ x := by
      have h₁ : Y m n x = crossoverNormalizedChannelWickSumOn (B m) crossoverCubicWickLag crossoverCubicWickLabel
          (c n) Finset.univ x := (crossoverNormalizedChannelWickSumOn_frame _ _ _ _ _).symm
      have h₂ : Z m n x = crossoverNormalizedChannelWickSumOn (B m) crossoverCubicWickLag crossoverCubicWickLabel
          c₀ Finset.univ x := (crossoverNormalizedChannelWickSumOn_frame _ _ _ _ _).symm
      rw [h₁, h₂]
      simp only [crossoverNormalizedChannelWickSumOn, sub_mul, Finset.sum_sub_distrib, mul_sub]
    simp_rw [hEq]
    have hn : (L n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLn.ne'
    simpa only [E, Finset.card_univ, Fintype.card_fin, div_self hn, mul_one] using
      integral_sq_crossoverNormalizedChannelWickSumOn_le (L := L n) (B m) crossoverCubicWickLag
        crossoverCubicWickLabel (fun a ↦ c n a - c₀ a) Finset.univ
  have hX : MemLp (X n) 2 μ[k,L n] := memLp_crossoverNormalizedFrameWickSum _ _ _
  have hY : MemLp (Y m n) 2 μ[k,L n] := memLp_crossoverNormalizedFrameWickSum _ _ _
  have hZ : MemLp (Z m n) 2 μ[k,L n] := memLp_crossoverNormalizedFrameWickSum _ _ _
  have hI₁ := (hX.sub hY).integrable_sq
  have hI₂ := (hY.sub hZ).integrable_sq
  calc
    _ ≤ ∫ x, 2*(X n x-Y m n x)^2 + 2*(Y m n x-Z m n x)^2 ∂μ[k,L n] := by
      apply integral_mono (hX.sub hZ).integrable_sq ((hI₁.const_mul _).add (hI₂.const_mul _))
      intro x
      change (X n x-Z m n x)^2 ≤ 2*(X n x-Y m n x)^2 + 2*(Y m n x-Z m n x)^2
      nlinarith only [sq_nonneg (X n x-2*Y m n x+Z m n x)]
    _ ≤ ε m := by
      have hSum : (∫ x, 2*(X n x-Y m n x)^2 + 2*(Y m n x-Z m n x)^2 ∂μ[k,L n]) =
          (∫ x, 2*(X n x-Y m n x)^2 ∂μ[k,L n]) + (∫ x, 2*(Y m n x-Z m n x)^2 ∂μ[k,L n]) :=
        integral_add (hI₁.const_mul _) (hI₂.const_mul _)
      rw [hSum, integral_const_mul, integral_const_mul]
      unfold ε
      linarith only [hXY, hYZ, hEn]

end NHBandPoisson
