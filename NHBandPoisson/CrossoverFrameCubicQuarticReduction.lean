module

public import NHBandPoisson.CrossoverFrameCyclicLowTaylor
public import NHBandPoisson.CrossoverFrameTaylorCoordinatePolynomial
public import NHBandPoisson.CrossoverQuadraticFrameTaylorLimit

/-! At critical width the exact positive action minus its quadratic
reference reduces to the scaled cubic and quartic sums in probability. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "X[" k "," L "]" => Fin L → HermitianMatrixCoordinates (k + 1)

def crossoverCyclicFrameTaylorCoefficient {k L : ℕ} (q : ℝ) (j : ℕ) (x : X[k,L]) : ℝ :=
  ∑ i, ((crossoverFrameChartActionPolynomial q (x ((finRotate L).symm i)) (x i)).coeff j).trace.re

theorem crossoverCyclicFrameTaylorError_eq_cubic_quartic
    {k L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (x : X[k,L]) (t : ℝ) :
    crossoverCyclicFrameTaylorError q (finRotate L).symm x t =
      (∑ i, ginibreFramePairRemainder q (t • x i, t • x ((finRotate L).symm i))) -
        (t ^ 3 * crossoverCyclicFrameTaylorCoefficient q 3 x +
          t ^ 4 * crossoverCyclicFrameTaylorCoefficient q 4 x) := by
  have hCoeff (j : ℕ) (hj : j < 3) : crossoverCyclicFrameTaylorCoefficient q j x =
      if j = 2 then ginibrePositiveFrameQuadratic q x else 0 :=
    sum_crossoverFrameChartLowTaylor_eq hq hq' x hj
  have hTaylor : (∑ i, crossoverFrameChartTaylorValue q (x ((finRotate L).symm i)) (x i) t) =
      t ^ 2 * ginibrePositiveFrameQuadratic q x +
        (t ^ 3 * crossoverCyclicFrameTaylorCoefficient q 3 x +
          t ^ 4 * crossoverCyclicFrameTaylorCoefficient q 4 x) := by
    unfold crossoverFrameChartTaylorValue
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    change (∑ j ∈ Finset.range 5, t ^ j * crossoverCyclicFrameTaylorCoefficient q j x) = _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hCoeff 0 (by decide),
      hCoeff 1 (by decide), hCoeff 2 (by decide)]
    norm_num
    rw [add_assoc]
  unfold crossoverCyclicFrameTaylorError
  rw [hTaylor]
  simp only [ginibreFramePairRemainder, Finset.sum_sub_distrib]
  rw [show (∑ i, ginibreFramePairTangentModel q (t • x i, t • x ((finRotate L).symm i))) =
    ginibrePositiveFrameQuadratic q (t • x) from sum_ginibreFramePairTangentModel_eq q (t • x),
    ginibrePositiveFrameQuadratic_smul]
  ring

theorem width_mul_crossoverCyclicFrameTaylorError_eq
    {k L : ℕ} {q W : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hW : 0 < W)
    (x : X[k,L]) :
    W * crossoverCyclicFrameTaylorError q (finRotate L).symm x (Real.sqrt W)⁻¹ =
      W * (∑ i, ginibreFramePairRemainder q ((Real.sqrt W)⁻¹ • x i,
        (Real.sqrt W)⁻¹ • x ((finRotate L).symm i))) -
        (crossoverCyclicFrameTaylorCoefficient q 3 x / Real.sqrt W +
          crossoverCyclicFrameTaylorCoefficient q 4 x / W) := by
  rw [crossoverCyclicFrameTaylorError_eq_cubic_quartic hq hq']
  set z := Real.sqrt W
  have hz : z ≠ 0 := (Real.sqrt_pos.mpr hW).ne'
  have hsq : z ^ 2 = W := Real.sq_sqrt hW.le
  rw [← hsq]
  field_simp

theorem tendsto_measureReal_crossoverFrameCubicQuarticReduction
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWinf : Tendsto W atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      (crossoverStandardizedClosedFrameLaw k (l n) (q n) (W n) (hFin n) : Measure X[k,l n + 1]).real
        {x | ε < |W n * (∑ i, ginibreFramePairRemainder (q n) ((Real.sqrt (W n))⁻¹ • x i,
            (Real.sqrt (W n))⁻¹ • x ((finRotate (l n + 1)).symm i))) -
          (crossoverCyclicFrameTaylorCoefficient (q n) 3 x / Real.sqrt (W n) +
            crossoverCyclicFrameTaylorCoefficient (q n) 4 x / W n)|}) atTop (𝓝 0) := by
  have ht := tendsto_measureReal_crossoverQuadraticFrameTaylorError q hq₀ hq₀' hδ hδ' hq
    hBulk hQL l hL W hW hWinf hτ hRatio k hFin (fun n ↦ (finRotate (l n + 1)).symm) hε
  refine ht.congr fun n ↦ ?_
  congr 1
  ext x
  change (ε < W n * |crossoverCyclicFrameTaylorError (q n) (finRotate (l n + 1)).symm x
    (Real.sqrt (W n))⁻¹|) ↔ _
  rw [← abs_of_pos (hW n), ← abs_mul, abs_of_pos (hW n)]
  rw [width_mul_crossoverCyclicFrameTaylorError_eq (hq n) ((hBulk n).trans (by linarith)) (hW n)]
  rfl

end NHBandPoisson
