module

public import NHBandPoisson.CrossoverFrameClosingTubeBounds
public import NHBandPoisson.CrossoverCubicRegressionDoubleCorrection

/-! On a bounded frozen tube, the error with two corrections has a
first-moment bound proportional to the mean absolute third coordinate. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n + 1)
local notation "B" => (Fin n × I) ⊕ I
local notation "Z" => EuclideanSpace ℝ (B × Fin 2)
local notation "X" => Fin n → HermitianMatrixCoordinates k

def crossoverCoupledShearSiteCorrection
    (K : Matrix J J ℂ) (a : Fin n → ℝ) (x : X) (s : ℝ)
    (z : Z) (i : J) (b : I × Fin 2) : ℝ :=
  let w := ginibreFrameCoupledFreeRow K ((a, x), z)
  let e := ginibreFrameFullConditionedRowSiteIndex n k
  s * (z (e (i, b)) - ginibreFrameFullConditionedRowSiteReadout a x w (i, b))

theorem integral_abs_crossoverCoupledShearDoubleCorrection_le
    {q δ W H D : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hk : 0 < k) (hn : 1 ≤ n) (hW : 0 < W) (hH : 0 ≤ H) (hD : 0 < D)
    (a : Fin n → ℝ) (x : X)
    (hE : ∀ i, ‖ginibreFrameClosingRowWeight a x i‖ ≤ H)
    (hInv : ‖(ginibreFrameMeanWeight (ginibreFrameClosingRowWeight a x))⁻¹‖ ≤ D)
    (u : J → ℝ) (e f : J → J) (b c : I × Fin 2) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    let F (z : Z) := ∑ i, u i *
      crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z (e i) b *
      crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z (f i) c
    let V := (12 / δ ^ 2) ^ 2
    let R := V * H / (3 / 2 * (D ^ 2)⁻¹)
    (∫ z, |F z| ∂gaussianProperComplex S) ≤
      (R ^ 2 * (2 * k : ℝ) * ((k : ℝ) * V * H ^ 2)) * ((∑ i, |u i|) / (n + 1 : ℝ)) := by
  intro K S F V R
  let E := ginibreFrameClosingRowWeight a x
  let T (i : J) := gaussianComplexMatrixRealification
    ((Real.sqrt (n + 1 : ℝ) : ℂ) • crossoverShearSiteRegression K E i)
  let Y := crossoverCoupledShearEndpoint a x (Real.sqrt W)
  let μ := gaussianProperComplex S
  let Q (z : Z) := ∑ j : I × Fin 2, (Y z j) ^ 2
  let A := (∑ i, |u i|) / (n + 1 : ℝ)
  let P := R ^ 2 * Fintype.card (I × Fin 2)
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hSolve (z : Z) (i : J) (j : I × Fin 2) :
      crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z i j = ∑ t, T i j t * Y z t :=
    crossoverCoupledShear_site_sub_eq_regression K hK a x (Real.sqrt W) z i j
  have hT (i : J) (j t : I × Fin 2) : |T i j t| ≤ R / Real.sqrt (n + 1 : ℝ) := by
    dsimp only [R, V]
    rw [div_div]
    exact abs_crossoverCoupledShearRegression_entry_le hq hδ hδ' hBulk hk hn hW hH hD
      a x hE hInv i j t
  have hR : 0 ≤ R := by dsimp [R, V]; positivity
  have hPoint (z : Z) : |F z| ≤ P * Q z * A := by
    dsimp only [F]
    simp_rw [hSolve]
    have h := abs_sum_crossoverCubicRegressionDoubleCorrection_le hR u (Y z)
      (fun i t ↦ T (e i) b t) (fun i t ↦ T (f i) c t)
      (fun i j ↦ by simpa only [Nat.cast_succ] using hT (e i) b j)
      (fun i j ↦ by simpa only [Nat.cast_succ] using hT (f i) c j)
    simpa only [P, Q, A, Nat.cast_succ] using h
  have hY (j : I × Fin 2) : MemLp (fun z ↦ Y z j) 2 μ :=
    memLp_crossoverCoupledShearEndpoint K a x (Real.sqrt W) j
  have hY₂ (j : I × Fin 2) : Integrable (fun z ↦ (Y z j) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hY j).aestronglyMeasurable).mp (hY j)
  have hQ : Integrable Q μ := integrable_finsetSum _ fun j _ ↦ hY₂ j
  have hQBound : (∫ z, Q z ∂μ) ≤ (k : ℝ) * V * H ^ 2 := by
    unfold Q
    rw [integral_finsetSum _ (fun j _ ↦ hY₂ j)]
    exact sum_integral_sq_crossoverCoupledShearEndpoint_cyclic_le hq hδ hδ' hBulk hn hW
      a x hH hE
  have hPA : 0 ≤ P * A := mul_nonneg (by dsimp [P]; positivity)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
  calc
    _ ≤ ∫ z, P * Q z * A ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) ((hQ.const_mul P).mul_const A)
        (ae_of_all _ hPoint)
    _ = P * (∫ z, Q z ∂μ) * A := by rw [integral_mul_const, integral_const_mul]
    _ ≤ P * ((k : ℝ) * V * H ^ 2) * A := by
      simpa only [mul_comm _ A, ← mul_assoc] using (mul_le_mul_of_nonneg_left hQBound hPA)
    _ = _ := by simp [P, A, Fintype.card_prod, mul_comm k 2]

end NHBandPoisson
