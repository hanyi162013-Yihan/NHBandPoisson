module

public import NHBandPoisson.GinibreCycleNormalizingFactors

/-! The Fourier denominator becomes small throughout the interior
bulk. A bounded scalar prefactor divided by this denominator is not a
suitable majorant unless it contains the matching determinant factor. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem prod_cycleTangentFactors_le_cycle_decay {q δ : ℝ}
    (hδ : 0<δ) (hq : 0≤q) (hBulk : q≤1-δ) (l : ℕ) :
    (∏ i ∈ Finset.range l, (1-cycleAveragingFourierValue (l+1) (i+1)) *
      (1+(1-2*q)*cycleAveragingFourierValue (l+1) (i+1))) ≤ (l+1:ℝ)^2*(2/3:ℝ)^l := by
  have h (i : ℕ) := cycleAveraging_massive_factor_bounds hδ hq hBulk (l+1) (i+1)
  have hp : (∏ i ∈ Finset.range l, (1+(1-2*q)*cycleAveragingFourierValue (l+1) (i+1))) ≤ 2^l := by
    simpa only [Finset.prod_const,Finset.card_range] using
      Finset.prod_le_prod₀ (s:=Finset.range l)
        (fun i _ ↦ (by positivity : 0≤min (2/3:ℝ) (2*δ)).trans (h i).1)
        (fun i _ ↦ (h i).2)
  rw [Finset.prod_mul_distrib,prod_one_sub_cycleAveragingFourierValue]
  push_cast
  apply (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq
  rw [div_pow]
  ring

theorem prod_cycleTangentFactors_pos {δ q : ℝ} (hδ : 0 < δ) (hq : 0 ≤ q) (hBulk : q ≤ 1-δ)
    (l : ℕ) :
    0 < (∏ i ∈ Finset.range l, (1-cycleAveragingFourierValue (l+1) (i+1)) *
      (1+(1-2*q)*cycleAveragingFourierValue (l+1) (i+1))) := by
  apply Finset.prod_pos
  intro i hi
  have hil := Finset.mem_range.mp hi
  have hm := (cycleAveraging_massive_factor_bounds hδ hq hBulk (l+1) (i+1)).1
  exact mul_pos (one_sub_cycleAveragingFourierValue_pos (by omega) (by omega))
    ((lt_min (by norm_num) (by positivity)).trans_le hm)

theorem tendsto_prod_cycleTangentFactors_zero {δ : ℝ} (hδ : 0<δ)
    (q : ℕ → ℝ) (hq : ∀ n, 0≤q n) (hBulk : ∀ n, q n≤1-δ) :
    Tendsto (fun n ↦ (∏ i ∈ Finset.range n, (1-cycleAveragingFourierValue (n+1) (i+1)) *
      (1+(1-2*q n)*cycleAveragingFourierValue (n+1) (i+1)))) atTop (𝓝 0) := by
  have hPow (k : ℕ) : Tendsto (fun n : ℕ ↦ (n:ℝ)^k*(2/3:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by norm_num)
  have h : Tendsto (fun n : ℕ ↦ (n+1:ℝ)^2*(2/3:ℝ)^n) atTop (𝓝 0) := by
    convert ((hPow 2).add ((hPow 1).const_mul 2)).add (hPow 0) using 1
    · ext n
      simp
      ring
    · simp
  exact squeeze_zero (fun n ↦ (prod_cycleTangentFactors_pos hδ (hq n) (hBulk n) n).le)
    (fun n ↦ prod_cycleTangentFactors_le_cycle_decay hδ (hq n) (hBulk n) n) h

theorem tendsto_inv_rankTwoCycleTangentFactors {δ : ℝ} (hδ : 0<δ)
    (q : ℕ → ℝ) (hq : ∀ n, 0≤q n) (hBulk : ∀ n, q n≤1-δ) :
    Tendsto (fun n ↦ (((∏ i ∈ Finset.range n, (1-cycleAveragingFourierValue (n+1) (i+1)) *
      (1+(1-2*q n)*cycleAveragingFourierValue (n+1) (i+1))):ℝ)^4)⁻¹) atTop atTop := by
  have h := (tendsto_prod_cycleTangentFactors_zero hδ q hq hBulk).pow 4
  have hzero : Tendsto (fun n ↦ (∏ i ∈ Finset.range n, (1-cycleAveragingFourierValue (n+1) (i+1)) *
      (1+(1-2*q n)*cycleAveragingFourierValue (n+1) (i+1)))^4) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using h,.of_forall fun n ↦ pow_pos
      (prod_cycleTangentFactors_pos hδ (hq n) (hBulk n) n) 4⟩
  exact tendsto_inv_nhdsGT_zero.comp hzero

end NHBandPoisson
