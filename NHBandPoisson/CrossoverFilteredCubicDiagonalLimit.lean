module

public import NHBandPoisson.CrossoverCubicDiagonalErrorLimit
public import NHBandPoisson.CrossoverCubicWickScore
public import NHBandPoisson.CrossoverFilteredOrientedSumMoments

/-! Under the unrestricted Gaussian filter, the diagonal centering
error of the complete cubic tends to zero after cubic scaling. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "A[" k "]" => Fin 2 × K[k]
local notation "B[" k "]" => (Fin 3 → A[k]) × (Fin 3 → Fin 2)
local notation "U[" k "," L "]" => Fin L × K[k] → ℝ
local notation "μ[" k "," L "]" => Measure.pi (fun _ : Fin L × K[k] ↦ gaussianReal 0 1)

def crossoverCubicAdjacentCovariance (q : ℝ) (L : ℕ) : Fin 2 → Fin 2 → ℝ :=
  let w := crossoverScalarARWeight q L
  crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance L w) (crossoverScalarFilterAdjacentCovariance L w)

set_option maxHeartbeats 6800000 in
theorem tendsto_measure_crossoverFilteredFrameCubicDiagonalError (k : ℕ)
    (n : ℕ → ℕ) (hn : ∀ j, 1 ≤ n j) (q s : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ j, 0 ≤ q j) (hBulk : ∀ j, q j ≤ 1 - δ)
    (hs : Tendsto s atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    let L j := n j + 1
    let w j := crossoverScalarARWeight (q j) (L j)
    let v j := crossoverCubicAdjacentCovariance (q j) (L j)
    let y j := crossoverFilteredFrameField (k := k) (Finset.range (L j)) (w j)
    Tendsto (fun j ↦ μ[k,L j] {x | ε ≤ ‖crossoverFrameCubicDiagonalError (q j) (v j) (y j x) / (s j : ℂ)‖})
      atTop (𝓝 0) := by
  intro L w v y
  obtain ⟨C, hC, hM⟩ := exists_crossoverFilteredOrientedSum_second_moment_bound k hδ hδ'
  let E (j : ℕ) (b : B[k]) (x : U[k,L j]) : ℂ :=
    ∑ i, crossoverCubicMeanError (v j) (crossoverFrameCubicComplexIndex b)
      (fun d ↦ crossoverCubicLocalComponent (y j x) i (crossoverFrameCubicComplexIndex b d))
      (fun d ↦ crossoverCubicDiagonalMean (y j x) (crossoverFrameCubicComplexIndex b d).2)
  have hE (b : B[k]) {e : ℝ} (he : 0 < e) :
      Tendsto (fun j ↦ μ[k,L j] {x | e ≤ ‖E j b x / (s j : ℂ)‖}) atTop (𝓝 0) :=
    tendsto_measure_crossoverCubicDiagonalError (fun j ↦ μ[k,L j]) (crossoverFrameCubicComplexIndex b)
      L (fun _ ↦ Nat.succ_pos _) s hs v y C hC
      (fun j a ↦ (hM (hq j) (hBulk j) (hn j)).1 (crossoverFrameCubicComplexIndex b a))
      (fun j a b' ↦ (hM (hq j) (hBulk j) (hn j)).2
        (crossoverFrameCubicComplexIndex b a) (crossoverFrameCubicComplexIndex b b')) he
  let F (j : ℕ) (x : U[k,L j]) := ‖crossoverFrameCubicDiagonalError (q j) (v j) (y j x) / (s j : ℂ)‖
  let D (j : ℕ) (b : B[k]) (x : U[k,L j]) :=
    ‖crossoverFrameCubicComplexWeight k (q j) b * (E j b x / (s j : ℂ))‖
  apply tendsto_measure_crossoverFiniteErrors (fun j ↦ μ[k,L j]) (Finset.univ : Finset B[k]) F D _ _ hε
  · refine Eventually.of_forall fun j x ↦ ?_
    unfold F crossoverFrameCubicDiagonalError
    rw [Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    by_cases h : crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b)
    · simp only [h, ite_true, mul_div_assoc, D, E]
      exact le_rfl
    · simp only [h, ite_false, zero_div, norm_zero]
      exact norm_nonneg _
  · intro b _ e he
    obtain ⟨M, hM₀, hMB⟩ := exists_norm_crossoverFrameCubicComplexWeight_le k b
    have hMp : 0 < M + 1 := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hE b (div_pos he hMp))
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    refine Eventually.of_forall fun j ↦ measure_mono fun x hx ↦ ?_
    have hBound := hMB (q j) (hq j) ((hBulk j).trans (sub_le_self _ hδ.le))
    have he' : e ≤ (M + 1) * ‖E j b x / (s j : ℂ)‖ := by
      change e ≤ D j b x at hx
      rw [show D j b x = _ from norm_mul _ _] at hx
      exact hx.trans (mul_le_mul_of_nonneg_right (hBound.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
    exact (div_le_iff₀ hMp).2 (by simpa [mul_comm] using he')

end NHBandPoisson
