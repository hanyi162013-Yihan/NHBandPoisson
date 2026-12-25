module

public import NHBandPoisson.CrossoverDriverCubicPhaseExpansion
public import NHBandPoisson.CrossoverFiniteProbabilityAssembly

/-! At any fixed rank, switching any one row changes the entire
scaled cubic Taylor score by a term vanishing in probability. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "I[" k "]" => Fin 2 × GinibreHermitianComponent (k + 1)
local notation "R[" k "]" => (Fin 3 → I[k]) × (Fin 3 → Fin 2)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

private theorem tendsto_measure_crossoverBalancedMonomialSwitch_of_row
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {r row : ℕ} (hRow : row < r)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ i, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    (a : Fin 3 → Fin 2 × GinibreHermitianComponent r)
    (ha : ∀ i : Fin r, (∑ d, crossoverFrameComplexPositiveCharge (a d).2 i) =
      ∑ d, crossoverFrameComplexNegativeCharge (a d).2 i)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) r {p |
      ε ≤ ‖crossoverDriverCubicMonomialSwitch (ginibreCyclicComplexRowCovariance (n i) (q i) (W i))
        (Real.sqrt (W i)) row a p‖}) atTop (𝓝 0) := by
  by_cases h : 0 < row
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show row + 1 ≤ r by omega)
    subst r
    exact tendsto_measure_crossoverBalancedMonomialSwitch hδ hδ' h m n q W hq hBulk hW hWide hn hWidth a ha hε
  · have he : row = 0 := by omega
    subst row
    let j : Fin r := ⟨0, hRow⟩
    have hNone (d : Fin 3) : crossoverFrameComplexComponentShearRow (a d).2 ≠ some j := by
      intro hd
      obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hd
      have hv : p.2.val.val = 0 := congrArg Fin.val hp
      have hLt : p.1.val < p.2.val.val := p.2.property
      omega
    have hZero (i : ℕ) (p : P[n i,r]) :
        crossoverDriverCubicMonomialSwitch (ginibreCyclicComplexRowCovariance (n i) (q i) (W i))
          (Real.sqrt (W i)) 0 a p = 0 :=
      crossoverDriverCubicMonomialSwitch_eq_zero_of_outside _ _ j a hNone p
    simp_rw [hZero, norm_zero, not_le.mpr hε, Set.ofPred_false, measure_empty]
    exact tendsto_const_nhds

set_option maxHeartbeats 14500000 in
theorem tendsto_measure_crossoverDriverCubicScore_row_switch
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k row : ℕ} (hRow : row < k + 1)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ i, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    let K (i : ℕ) := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
    let s (i : ℕ) := Real.sqrt (W i)
    let A (i : ℕ) (p : P[n i,k+1]) (j : ℕ) := crossoverDriverCubicScore (K i) (q i) (s i) j p
    Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1) {p |
      ε ≤ |(A i p (row + 1) - A i p row) / s i|}) atTop (𝓝 0) := by
  intro K s A
  let μ (i : ℕ) := crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1)
  let V (b : R[k]) := crossoverFrameCubicComplexIndex b
  let H (i : ℕ) (p : P[n i,k+1]) := |(A i p (row + 1) - A i p row) / s i|
  let E (i : ℕ) (b : R[k]) (p : P[n i,k+1]) :=
    ‖if crossoverFrameCubicBalanced (V b) then crossoverFrameCubicComplexWeight k (q i) b *
          crossoverDriverCubicMonomialSwitch (K i) (s i) row (V b) p else 0‖
  refine tendsto_measure_crossoverFiniteErrors μ (Finset.univ : Finset R[k]) H E
    (Eventually.of_forall fun i p ↦ ?_) (fun b _ ↦ ?_) hε
  · change |(A i p (row + 1) - A i p row) / s i| ≤ ∑ b, E i b p
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    change ‖(((crossoverDriverCubicScore (K i) (q i) (s i) (row + 1) p -
      crossoverDriverCubicScore (K i) (q i) (s i) row p) / s i : ℝ) : ℂ)‖ ≤ _
    rw [ofReal_crossoverDriverCubicScore_row_switch]
    exact norm_sum_le _ _
  · intro ζ hζ
    by_cases hb : crossoverFrameCubicBalanced (V b)
    · obtain ⟨C, hC, hBound⟩ := exists_norm_crossoverFrameCubicComplexWeight_le k b
      let d := ζ / (C + 1)
      have hd : 0 < d := div_pos hζ (by positivity)
      have hT := tendsto_measure_crossoverBalancedMonomialSwitch_of_row hδ hδ' hRow n q W
        hq hBulk hW hWide hn hWidth (V b) hb hd
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      apply Eventually.of_forall
      intro i
      apply measure_mono
      intro p hp
      by_contra h
      have hq₁ : q i ≤ 1 := (hBulk i).trans (by linarith only [hδ])
      have hNorm : ‖crossoverFrameCubicComplexWeight k (q i) b‖ ≤ C := hBound (q i) (hq i) hq₁
      let X := crossoverDriverCubicMonomialSwitch (K i) (s i) row (V b) p
      have hz : ‖X‖ < d := lt_of_not_ge h
      have hp' : ζ ≤ ‖crossoverFrameCubicComplexWeight k (q i) b * X‖ := by
        change ζ ≤ E i b p at hp
        unfold E at hp
        rwa [ite_eq_left hb] at hp
      rw [Complex.norm_mul] at hp'
      have hLe := mul_le_mul hNorm hz.le (norm_nonneg X) hC
      have hSmall : C * d < ζ := by
        unfold d
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith only [hζ]
      exact (not_lt_of_ge (hp'.trans hLe)) hSmall
    · have hZero (i : ℕ) (p : P[n i,k+1]) : E i b p = 0 := by unfold E; rw [ite_eq_right hb, norm_zero]
      simp_rw [hZero, not_le.mpr hζ, Set.ofPred_false, measure_empty]
      exact tendsto_const_nhds

end NHBandPoisson
