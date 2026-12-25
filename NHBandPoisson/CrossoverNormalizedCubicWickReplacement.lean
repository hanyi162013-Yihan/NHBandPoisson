module

public import NHBandPoisson.CrossoverNormalizedCubicDiagonalLimit

/-! The actual scaled positive cubic is approximated by the
unrestricted Wick cubic under the normalized quadratic reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n (k+1)

def crossoverDriverCubicWickDifference {n k : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (q s : ℝ) (p : P[n,k]) : ℂ :=
  let x := crossoverHierarchicalFrameDriverReadout K (k+1) p
  let v := crossoverCubicAdjacentCovariance q (n+1)
  let w := crossoverFrameCubicWickScore q v (crossoverStandardizedFreeDriverFrame K s p)
  ((crossoverCyclicFrameTaylorCoefficient q 3 (fun i ↦ s • ginibreFrameCloseCoordinates x.1 i) : ℂ) - w) / (s : ℂ)

theorem crossoverDriverCubicWickDifference_eq {n k : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (q s : ℝ) (p : P[n,k]) :
    crossoverDriverCubicWickDifference K q s p =
      (crossoverDriverCubicShearDifference K q s p : ℂ) +
      crossoverFrameCubicDiagonalError q (crossoverCubicAdjacentCovariance q (n+1))
        (crossoverStandardizedFreeDriverFrame K s p) / (s : ℂ) := by
  let x := crossoverHierarchicalFrameDriverReadout K (k+1) p
  let v := crossoverCubicAdjacentCovariance q (n+1)
  let y := crossoverStandardizedFreeDriverFrame K s p
  let a : ℂ := crossoverCyclicFrameTaylorCoefficient q 3 (fun i ↦ s • ginibreFrameCloseCoordinates x.1 i)
  let b : ℂ := crossoverCyclicFrameTaylorCoefficient q 3 (crossoverFrameSubtractDiagonalMean y)
  let w := crossoverFrameCubicWickScore q v y
  let e := crossoverFrameCubicDiagonalError q v y
  have h : b = w + e :=
    ofReal_crossoverCyclicFrameTaylorCoefficient_subtractDiagonalMean_eq_wick_add_error (Nat.succ_pos n) q v y
  have hs : (crossoverDriverCubicShearDifference K q s p : ℂ) = (a - b) / (s : ℂ) := by
    rw [crossoverDriverCubicShearDifference_eq_diagonal_projection, Complex.ofReal_div, Complex.ofReal_sub]
    change (a - (crossoverCyclicFrameTaylorCoefficient q 3 (s • crossoverFrameSubtractDiagonalMean x.2) : ℂ)) /
      (s : ℂ) = _
    rw [← crossoverFrameSubtractDiagonalMean_real_smul]
    rfl
  change (a - w) / (s : ℂ) = (crossoverDriverCubicShearDifference K q s p : ℂ) + e / (s : ℂ)
  rw [hs, h]
  ring

set_option maxHeartbeats 6600000 in
theorem tendsto_measure_crossoverNormalizedDriverCubicWickDifference
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    let K n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
    let s n := Real.sqrt (W n)
    Tendsto (fun n ↦ crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n) {p |
      ε ≤ ‖crossoverDriverCubicWickDifference (K n) (q n) (s n) p‖}) atTop (𝓝 0) := by
  intro K s
  let μ (n : ℕ) := crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n)
  let F (n : ℕ) (p : P[l n,k]) := ‖crossoverDriverCubicWickDifference (K n) (q n) (s n) p‖
  let D₀ (n : ℕ) (p : P[l n,k]) := |crossoverDriverCubicShearDifference (K n) (q n) (s n) p|
  let D₁ (n : ℕ) (p : P[l n,k]) := ‖crossoverFrameCubicDiagonalError (q n)
    (crossoverCubicAdjacentCovariance (q n) (l n+1))
    (crossoverStandardizedFreeDriverFrame (K n) (s n) p) / (s n : ℂ)‖
  let D (n : ℕ) (i : Fin 2) := if i = 0 then D₀ n else D₁ n
  change Tendsto (fun n ↦ μ n {p | ε ≤ F n p}) atTop (𝓝 0)
  refine tendsto_measure_crossoverFiniteErrors μ (Finset.univ : Finset (Fin 2)) F D
    (Eventually.of_forall fun n p ↦ ?_) ?_ hε
  · unfold F
    rw [crossoverDriverCubicWickDifference_eq, Fin.sum_univ_two]
    simpa only [D, D₀, D₁, ite_true, ite_false, show (1 : Fin 2) ≠ 0 by decide, Complex.norm_real, Real.norm_eq_abs] using
      (norm_add_le (crossoverDriverCubicShearDifference (K n) (q n) (s n) p : ℂ)
        (crossoverFrameCubicDiagonalError (q n) (crossoverCubicAdjacentCovariance (q n) (l n+1))
          (crossoverStandardizedFreeDriverFrame (K n) (s n) p) / (s n : ℂ)))
  · intro i _ a ha
    fin_cases i
    · exact tendsto_measure_crossoverNormalizedDriverCubicShearDifference q hq₀ hq₀' hδ hδ' hq hBulk
        hQL l hL W hW hWide hτ hRatio k hFin ha
    · exact tendsto_measure_crossoverNormalizedDriverCubicDiagonalError q hq₀ hq₀' hδ hδ' hq hBulk
        hQL l hL W hW hWide hτ hRatio k hFin ha

end NHBandPoisson
