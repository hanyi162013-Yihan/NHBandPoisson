module

public import NHBandPoisson.CrossoverDriverCubicRowSwitch

/-! The complete shear replacement error in the scaled cubic action
vanishes by summing the finitely many row switches. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

theorem tendsto_measure_crossoverDriverCubicScore_shear_replacement
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ i, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    let K (i : ℕ) := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
    let s (i : ℕ) := Real.sqrt (W i)
    let A (i : ℕ) (p : P[n i,k+1]) (j : ℕ) := crossoverDriverCubicScore (K i) (q i) (s i) j p
    Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1) {p |
      ε ≤ |(A i p (k + 1) - A i p 0) / s i|}) atTop (𝓝 0) := by
  intro K s A
  let μ (i : ℕ) := crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1)
  let F (i : ℕ) (p : P[n i,k+1]) := |(A i p (k + 1) - A i p 0) / s i|
  let E (i j : ℕ) (p : P[n i,k+1]) := |(A i p (j + 1) - A i p j) / s i|
  refine tendsto_measure_crossoverFiniteErrors μ (Finset.range (k + 1)) F E
    (Eventually.of_forall fun i p ↦ ?_) (fun j hj ↦ ?_) hε
  · unfold F E
    rw [← Finset.sum_range_sub (A i p), Finset.sum_div]
    exact Finset.abs_sum_le_sum_abs _ _
  · intro ζ hζ
    exact tendsto_measure_crossoverDriverCubicScore_row_switch hδ hδ' (Finset.mem_range.mp hj) n q W
      hq hBulk hW hWide hn hWidth hζ

def crossoverDriverCubicShearDifference {n k : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (q s : ℝ) (p : P[n,k+1]) : ℝ :=
  let x := crossoverHierarchicalFrameDriverReadout K (k + 1) p
  let closed (i : Fin (n + 1)) := ginibreFrameCloseCoordinates x.1 i
  let mixed (i : Fin (n + 1)) := ((closed i).1, (x.2 i).2)
  (crossoverCyclicFrameTaylorCoefficient q 3 (fun i ↦ s • closed i) -
    crossoverCyclicFrameTaylorCoefficient q 3 (fun i ↦ s • mixed i)) / s

theorem crossoverDriverCubicScore_endpoint_difference {n k : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (q s : ℝ) (p : P[n,k+1]) :
    (crossoverDriverCubicScore K q s (k + 1) p - crossoverDriverCubicScore K q s 0 p) / s =
      crossoverDriverCubicShearDifference K q s p := by
  unfold crossoverDriverCubicScore crossoverDriverCubicShearDifference crossoverFrameDriverShearHybrid
  simp only [crossoverFrameCubicShearHybrid_full, crossoverFrameCubicShearHybrid_zero]

theorem tendsto_measure_crossoverDriverCubicShearDifference
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ i, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1) {p |
      ε ≤ |crossoverDriverCubicShearDifference (ginibreCyclicComplexRowCovariance (n i) (q i) (W i))
        (q i) (Real.sqrt (W i)) p|}) atTop (𝓝 0) := by
  simpa only [crossoverDriverCubicScore_endpoint_difference] using
    tendsto_measure_crossoverDriverCubicScore_shear_replacement hδ hδ' k n q W hq hBulk
      hW hWide hn hWidth hε

end NHBandPoisson
