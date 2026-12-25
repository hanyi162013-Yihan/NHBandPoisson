module

public import NHBandPoisson.CrossoverCubicDiagonalWickProjection

/-! The cyclic positive Taylor cubic after the diagonal projection
is the sum of its Wick statistic and a controlled error. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "A[" k "]" => Fin 2 × GinibreHermitianComponent (k + 1)
local notation "B[" k "]" => (Fin 3 → A[k]) × (Fin 3 → Fin 2)
local notation "F[" k "," L "]" => Fin L → HermitianMatrixCoordinates (k + 1)

def crossoverFrameCubicWickScore {k L : ℕ} (q : ℝ) (v : Fin 2 → Fin 2 → ℝ) (y : F[k,L]) : ℂ :=
  ∑ b : B[k], if crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b) then
    crossoverFrameCubicComplexWeight k q b *
      ∑ i, crossoverCubicWickMonomial v (crossoverFrameCubicComplexIndex b)
        (fun d ↦ crossoverCubicLocalComponent y i (crossoverFrameCubicComplexIndex b d)) else 0

def crossoverFrameCubicDiagonalError {k L : ℕ} (q : ℝ) (v : Fin 2 → Fin 2 → ℝ) (y : F[k,L]) : ℂ :=
  ∑ b : B[k], if crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b) then
    crossoverFrameCubicComplexWeight k q b *
      ∑ i, crossoverCubicMeanError v (crossoverFrameCubicComplexIndex b)
        (fun d ↦ crossoverCubicLocalComponent y i (crossoverFrameCubicComplexIndex b d))
        (fun d ↦ crossoverCubicDiagonalMean y (crossoverFrameCubicComplexIndex b d).2) else 0

set_option maxHeartbeats 4200000 in
theorem ofReal_crossoverCyclicFrameTaylorCoefficient_three_eq_balanced_sum {k L : ℕ} (q : ℝ) (y : F[k,L]) :
    (crossoverCyclicFrameTaylorCoefficient q 3 y : ℂ) =
      ∑ b : B[k], if crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b) then
        crossoverFrameCubicComplexWeight k q b *
          ∑ i, ∏ d, crossoverCubicLocalComponent y i (crossoverFrameCubicComplexIndex b d)
      else 0 := by
  let e := (finRotate L).symm
  let p (i : Fin L) := (y i, y (e i))
  have hRead (i : Fin L) (a : A[k]) : crossoverFrameComplexComponent (crossoverAdjacentFrameInput (p i) a.1) a.2 =
      crossoverCubicLocalComponent y i a := by
    unfold crossoverCubicLocalComponent
    rw [crossoverFrameAdjacentSitePerm_apply]
    unfold p crossoverAdjacentFrameInput crossoverFrameAdjacentSite
    split_ifs <;> rfl
  unfold crossoverCyclicFrameTaylorCoefficient
  rw [Complex.ofReal_sum]
  change (∑ i, (((crossoverFrameChartActionPolynomial q (p i).2 (p i).1).coeff 3).trace.re : ℂ)) = _
  simp only [ofReal_trace_re_coeff_crossoverFrameChartActionPolynomial_three_eq_balanced_sum,
    crossoverFrameCubicComplexMonomial, hRead]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp [← Finset.mul_sum]

theorem ofReal_crossoverCyclicFrameTaylorCoefficient_subtractDiagonalMean_eq_wick_add_error {k L : ℕ}
    (hL : 0 < L) (q : ℝ) (v : Fin 2 → Fin 2 → ℝ) (y : F[k,L]) :
    (crossoverCyclicFrameTaylorCoefficient q 3 (crossoverFrameSubtractDiagonalMean y) : ℂ) =
      crossoverFrameCubicWickScore q v y + crossoverFrameCubicDiagonalError q v y := by
  rw [ofReal_crossoverCyclicFrameTaylorCoefficient_three_eq_balanced_sum]
  unfold crossoverFrameCubicWickScore crossoverFrameCubicDiagonalError
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b)
  · simp only [hb, ite_true, sum_crossoverCubicDiagonalProjection_eq_wick_add_error hL y v _ hb, mul_add]
  · simp [hb]

theorem crossoverFrameSubtractDiagonalMean_real_smul {k L : ℕ} (s : ℝ) (y : F[k,L]) :
    crossoverFrameSubtractDiagonalMean (s • y) = s • crossoverFrameSubtractDiagonalMean y := by
  funext i
  apply Prod.ext
  · funext a
    change s * (y i).1 a - (∑ j, s * (y j).1 a) / (L : ℝ) =
      s * ((y i).1 a - (∑ j, (y j).1 a) / (L : ℝ))
    rw [← Finset.mul_sum, mul_sub, mul_div_assoc]
  · rfl

end NHBandPoisson
