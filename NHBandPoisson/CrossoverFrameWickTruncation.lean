module

public import NHBandPoisson.CrossoverFrameInnovationWickSum
public import NHBandPoisson.CrossoverWickFilterTail
public import NHBandPoisson.CrossoverScalarCubicCLT

/-! The fixed-rank Wick sum has a uniform mean-square approximation
by finitely many geometric lags, and each retained coefficient converges. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local instance (k : ℕ) : DecidableEq (CrossoverCubicWickTerm k) := Classical.decEq _

theorem continuous_crossoverCubicWickComponentCoefficient {k : ℕ}
    (b : CrossoverCubicWickComponent k) : Continuous (fun q ↦ crossoverCubicWickComponentCoefficient q b) := by
  unfold crossoverCubicWickComponentCoefficient
  dsimp only
  split_ifs
  · apply Complex.continuous_re.comp
    apply Continuous.mul_const
    apply Continuous.mul_const
    apply Continuous.mul_const
    unfold crossoverFrameCubicComplexWeight
    exact (Complex.continuous_ofReal.comp (continuous_crossoverFrameTaylorCoordinateCoefficient k 3 b.1.1)).mul continuous_const
  · exact continuous_const

theorem tendsto_crossoverCubicWickCoefficient {k : ℕ} (b : CrossoverCubicWickTerm k)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1 - δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 - δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ crossoverCubicWickCoefficient (q n) (crossoverScalarARWeight (q n) (L n)) b) atTop
      (𝓝 (crossoverCubicWickCoefficient q₀ (crossoverScalarInfiniteARWeight q₀) b)) := by
  have hw := tendsto_crossoverScalarARWeight hδ hδ' h₀ h₀' q hq hBulk L hL
  exact ((continuous_crossoverCubicWickComponentCoefficient b.1).continuousAt.tendsto.comp hq).mul
    (((hw b.2.1).mul (hw b.2.2.1)).mul (hw b.2.2.2))

theorem exists_sum_abs_crossoverCubicWickComponentCoefficient_le (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      (∑ b : CrossoverCubicWickComponent k, |crossoverCubicWickComponentCoefficient q b|) ≤ M := by
  choose M hM hBd using exists_norm_crossoverFrameCubicComplexWeight_le k
  let N (b : CrossoverCubicWickComponent k) :=
    let r := crossoverFrameCubicComplexIndex b.1
    M b.1 * ‖crossoverOrientedComponentRealWeight (r 0).2 b.2.1‖ *
      ‖crossoverOrientedComponentRealWeight (r 1).2 b.2.2.1‖ *
      ‖crossoverOrientedComponentRealWeight (r 2).2 b.2.2.2‖
  have hN : ∀ b, 0 ≤ N b := fun b ↦ by
    have h := hM b.1
    dsimp [N]
    positivity
  refine ⟨∑ b, N b, Finset.sum_nonneg (fun b _ ↦ hN b), fun q hq hq' ↦ ?_⟩
  refine Finset.sum_le_sum fun b _ ↦ ?_
  unfold crossoverCubicWickComponentCoefficient
  dsimp only
  split_ifs
  · refine (Complex.abs_re_le_norm _).trans ?_
    simp only [N, norm_mul]
    gcongr
    exact hBd _ _ hq hq'
  · rw [abs_zero]
    exact hN b

theorem crossoverCubicWickTerms_range_sdiff (k n m : ℕ) :
    crossoverCubicWickTerms k (Finset.range n) \ crossoverCubicWickTerms k (Finset.range m) =
      Finset.univ ×ˢ crossoverDiscardedWickLags n m := by
  classical
  ext a
  simp only [crossoverCubicWickTerms, crossoverDiscardedWickLags, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_filter]
  omega

set_option maxHeartbeats 6000000 in
theorem exists_integral_sq_crossoverFrameInnovationWickSum_truncate_le (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 - δ →
      ∀ {L m : ℕ}, 0 < L → m ≤ L →
      let w := crossoverScalarARWeight q L
      (∫ x : Fin L × K[k] → ℝ, (((Real.sqrt L)⁻¹) *
        (crossoverFrameInnovationWickSumOn q (Finset.range L) w Finset.univ x -
          crossoverFrameInnovationWickSumOn q (Finset.range m) w Finset.univ x))^2
        ∂Measure.pi (fun _ : Fin L × K[k] ↦ gaussianReal 0 1)) ≤ C * (1 - δ/2)^(2*m) := by
  obtain ⟨M, hM, hBound⟩ := exists_sum_abs_crossoverCubicWickComponentCoefficient_le k
  let D := 12 / δ^2
  let a := 1 - δ / 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ha : 0 ≤ a := by dsimp [a]; linarith
  refine ⟨162 * M^2 * D^6, by positivity, ?_⟩
  intro q hq hBulk L m hL hm w
  let B := crossoverCubicWickTerms k (Finset.range L) \ crossoverCubicWickTerms k (Finset.range m)
  let u (b : CrossoverCubicWickTerm k) := crossoverCubicWickReadout (L := L) b
  let c := crossoverCubicWickCoefficient (k := k) q w
  have hTerm : crossoverCubicWickTerms k (Finset.range m) ⊆ crossoverCubicWickTerms k (Finset.range L) := by
    unfold crossoverCubicWickTerms
    exact Finset.product_subset_product (fun _ h ↦ h)
      (Finset.product_subset_product (Finset.range_mono hm)
        (Finset.product_subset_product (Finset.range_mono hm) (Finset.range_mono hm)))
  have hF (x : Fin L × K[k] → ℝ) :
      crossoverFrameInnovationWickSumOn q (Finset.range L) w Finset.univ x -
        crossoverFrameInnovationWickSumOn q (Finset.range m) w Finset.univ x =
      ∑ b ∈ B, c b * ∑ i, crossoverWickTriple (fun r ↦ u b r i) x := by
    unfold crossoverFrameInnovationWickSumOn B c u
    rw [← Finset.sum_sdiff hTerm]
    ring
  have hA : (∑ j ∈ Finset.range L, |w j|) ≤ D := by
    simpa only [Nat.Ico_zero_eq_range, pow_zero, mul_one] using
      sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk hL (Nat.zero_le L)
  have hT : (∑ j ∈ Finset.Ico m L, |w j|) ≤ D * a^m :=
    sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk hL hm
  have hLag : (∑ j ∈ crossoverDiscardedWickLags L m, |w j.1*w j.2.1*w j.2.2|) ≤ 3 * D^3 * a^m := by
    refine (sum_abs_crossoverDiscardedWickLags_le w L m).trans ?_
    calc
      _ ≤ 3 * D^2 * (D * a^m) := by gcongr
      _ = _ := by ring
  have hCoef : (∑ b ∈ B, |c b|) ≤ M * (3 * D^3 * a^m) := by
    have hBc := hBound q hq (hBulk.trans (sub_le_self _ hδ.le))
    unfold B c
    rw [crossoverCubicWickTerms_range_sdiff, Finset.sum_product]
    simp only [crossoverCubicWickCoefficient, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul hBc (by simpa only [abs_mul] using hLag)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) hM
  have hV := integral_sq_crossoverWeightedWickSiteSum_le B u c Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hV
  simp_rw [hF, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
  refine (mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr (Nat.cast_nonneg L))).trans ?_
  rw [show (1 - δ/2)^(2*m) = (a^m)^2 by rw [← pow_mul, Nat.mul_comm]]
  have h := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hCoef 2
  calc
    _ ≤ (L : ℝ)⁻¹ * ((L : ℝ) * 18 * (M * (3 * D^3 * a^m))^2) := by gcongr
    _ = _ := by
      have hL₀ : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hL₀, one_mul]
      ring

end NHBandPoisson
