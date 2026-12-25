module

public import NHBandPoisson.CrossoverBalancedMonomialSwitch
public import NHBandPoisson.CrossoverFrameCubicQuarticReduction

/-! The actual cubic Taylor score on each hybrid is its finite
balanced monomial sum, with width-independent coefficient bounds. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

local notation "I[" k "]" => Fin 2 × GinibreHermitianComponent (k + 1)
local notation "R[" k "]" => (Fin 3 → I[k]) × (Fin 3 → Fin 2)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

def crossoverDriverCubicScore {n k : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (q s : ℝ) (cutoff : ℕ) (p : P[n,k+1]) : ℝ :=
  crossoverCyclicFrameTaylorCoefficient q 3
    (fun i ↦ s • crossoverFrameDriverShearHybrid K cutoff p i)

theorem crossoverFrameComplexComponent_real_smul {r : ℕ}
    (s : ℝ) (x : HermitianMatrixCoordinates r) (a : GinibreHermitianComponent r) :
    crossoverFrameComplexComponent (s • x) a = (s : ℂ) * crossoverFrameComplexComponent x a := by
  rcases a with i | (p | p)
  · change ((s * x.1 i : ℝ) : ℂ) = (s : ℂ) * (x.1 i : ℂ)
    exact Complex.ofReal_mul s (x.1 i)
  · rfl
  · change conj ((s : ℂ) * x.2 p) = (s : ℂ) * conj (x.2 p)
    rw [map_mul, Complex.conj_ofReal]

set_option maxHeartbeats 12000000 in
theorem ofReal_crossoverDriverCubicScore_eq_balanced_sum {n k : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (q s : ℝ) (cutoff : ℕ) (p : P[n,k+1]) :
    (crossoverDriverCubicScore K q s cutoff p : ℂ) =
      ∑ b : R[k], if crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b) then
        crossoverFrameCubicComplexWeight k q b *
          crossoverDriverCubicMonomialSum K s cutoff (crossoverFrameCubicComplexIndex b) p else 0 := by
  let J := Fin (n + 1)
  let x (i : J) := s • crossoverFrameDriverShearHybrid K cutoff p i
  let e := (finRotate (n + 1)).symm
  let U (i : J) := (x i, x (e i))
  let V (i : J) (a : Fin 3 → I[k]) := crossoverFrameCubicComplexMonomial a (U i)
  have hRead (i : J) (a : Fin 3 → I[k]) :
      V i a = ∏ d, crossoverStandardizedDriverHybridComponent K s cutoff p
        (crossoverFrameAdjacentSitePerm (n + 1) (a d).1 i) (a d).2 := by
    unfold V crossoverFrameCubicComplexMonomial
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    let t := (a d).1
    have h : crossoverAdjacentFrameInput (U i) t =
        x (crossoverFrameAdjacentSitePerm (n + 1) t i) := by
      rw [crossoverFrameAdjacentSitePerm_apply]
      unfold crossoverFrameAdjacentSite crossoverAdjacentFrameInput
      by_cases ht : t = 0 <;> simp [ht, U, e]
    rw [h]
    exact crossoverFrameComplexComponent_real_smul s _ _
  have hLocal (i : J) :
      (((crossoverFrameChartActionPolynomial q (x (e i)) (x i)).coeff 3).trace.re : ℂ) =
        ∑ b : R[k], if crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b) then
          crossoverFrameCubicComplexWeight k q b * V i (crossoverFrameCubicComplexIndex b) else 0 :=
    ofReal_trace_re_coeff_crossoverFrameChartActionPolynomial_three_eq_balanced_sum q (U i)
  unfold crossoverDriverCubicScore crossoverCyclicFrameTaylorCoefficient
  rw [Complex.ofReal_sum]
  change (∑ i, (((crossoverFrameChartActionPolynomial q (x (e i)) (x i)).coeff 3).trace.re : ℂ)) = _
  simp_rw [hLocal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b)
  · simp only [h, ite_true, ← Finset.mul_sum, hRead]
    rfl
  · simp [h]

theorem ofReal_crossoverDriverCubicScore_row_switch {n k : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (q s : ℝ) (cutoff : ℕ) (p : P[n,k+1]) :
    (((crossoverDriverCubicScore K q s (cutoff + 1) p - crossoverDriverCubicScore K q s cutoff p) / s : ℝ) : ℂ) =
      ∑ b : R[k], if crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b) then
        crossoverFrameCubicComplexWeight k q b *
          crossoverDriverCubicMonomialSwitch K s cutoff (crossoverFrameCubicComplexIndex b) p else 0 := by
  rw [Complex.ofReal_div, Complex.ofReal_sub, ofReal_crossoverDriverCubicScore_eq_balanced_sum,
    ofReal_crossoverDriverCubicScore_eq_balanced_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b)
  · simp only [h, ite_true, crossoverDriverCubicMonomialSwitch, ← mul_sub, mul_div_assoc]
  · simp [h]

theorem exists_norm_crossoverFrameCubicComplexWeight_le (k : ℕ) (b : R[k]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ‖crossoverFrameCubicComplexWeight k q b‖ ≤ C := by
  let B := ∑ r : Fin 3 → I[k], (|crossoverFrameTaylorCoordinateCoefficient k 3 0 r| +
    |crossoverFrameTaylorCoordinateCoefficient k 3 1 r|)
  let C := ∏ d, ‖crossoverFrameComplexComponentWeight (b.1 d).2 (b.2 d)‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨B * C, mul_nonneg hB hC, fun q hq hq' ↦ ?_⟩
  unfold crossoverFrameCubicComplexWeight
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  refine mul_le_mul_of_nonneg_right ((Finset.single_le_sum
    (f := fun r : Fin 3 → I[k] ↦ |crossoverFrameTaylorCoordinateCoefficient k 3 q r|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b.1)).trans
      (sum_abs_crossoverFrameTaylorCoordinateCoefficient_le k 3 hq hq')) hC

end NHBandPoisson
