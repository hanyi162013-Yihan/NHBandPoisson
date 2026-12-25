module

public import NHBandPoisson.CrossoverCoupledShearDoubleCorrection
public import NHBandPoisson.CrossoverFreeShearLinearVariance
public import NHBandPoisson.CrossoverCubicRegressionEndpointSum

/-! A single correction with another factor in the same row is
controlled by the linear Gaussian variance conditional on the frozen data. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n + 1)
local notation "Z" => EuclideanSpace ℝ (((Fin n × I) ⊕ I) × Fin 2)

theorem integral_abs_crossoverCoupledShearSingleCorrection_sameRow_le
    {q δ W H D : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hk : 0 < k) (hn : 1 ≤ n) (hW : 0 < W) (hH : 0 ≤ H) (hD : 0 < D)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k)
    (hE : ∀ i, ‖ginibreFrameClosingRowWeight a x i‖ ≤ H)
    (hInv : ‖(ginibreFrameMeanWeight (ginibreFrameClosingRowWeight a x))⁻¹‖ ≤ D)
    (u : J → ℝ) (e : J → J) (f : Equiv.Perm J) (b c : I × Fin 2) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    let F (z : Z) := ∑ i, u i *
      crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z (e i) b *
      (Real.sqrt W * crossoverUnrestrictedShearComponents z c (f i))
    let V := (12 / δ ^ 2) ^ 2
    let R := V * H / (3 / 2 * (D ^ 2)⁻¹)
    (∫ z, |F z / Real.sqrt W| ∂gaussianProperComplex S) ≤
      ((k : ℝ) * V * H ^ 2 + (2 * k : ℝ) * (V / 2 * (R ^ 2 * ((∑ i, (u i) ^ 2) / (n + 1 : ℝ))))) /
        (2 * Real.sqrt W) := by
  intro K S F V R
  let E := ginibreFrameClosingRowWeight a x
  let T (i : J) := gaussianComplexMatrixRealification
    ((Real.sqrt (n + 1 : ℝ) : ℂ) • crossoverShearSiteRegression K E i)
  let Y (j : I × Fin 2) (z : Z) := crossoverCoupledShearEndpoint a x (Real.sqrt W) z j
  let U (j : I × Fin 2) (i : J) := T (e i) b j * u i
  let X (i : J) (z : Z) := Real.sqrt W * crossoverUnrestrictedShearComponents z c (f i)
  let G (j : I × Fin 2) (z : Z) := ∑ i, U j i * X i z
  let μ := gaussianProperComplex S
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hSolve (z : Z) (i : J) (j : I × Fin 2) :
      crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z i j = ∑ t, T i j t * Y t z :=
    crossoverCoupledShear_site_sub_eq_regression K hK a x (Real.sqrt W) z i j
  have hCoeff (i : J) (j : I × Fin 2) : |T (e i) b j| ≤ R / Real.sqrt (n + 1 : ℝ) := by
    dsimp only [R, V]
    rw [div_div]
    exact abs_crossoverCoupledShearRegression_entry_le hq hδ hδ' hBulk hk hn hW hH hD
      a x hE hInv (e i) b j
  have hSq (j : I × Fin 2) : (∑ i, (U j i) ^ 2) ≤ R ^ 2 * ((∑ i, (u i) ^ 2) / (n + 1 : ℝ)) := by
    simpa only [U, Nat.cast_succ] using sum_sq_crossoverCubicRegressionWeightedCoefficient_le
      (fun i ↦ T (e i) b j) u (fun i ↦ by simpa only [Nat.cast_succ] using hCoeff i j)
  have hFactor (z : Z) : F z = ∑ j, Y j z * G j z := by
    change (∑ i, u i * crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z (e i) b * X i z) = _
    simp_rw [hSolve, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold G
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold U; ring
  have hY (j : I × Fin 2) : MemLp (Y j) 2 μ :=
    memLp_crossoverCoupledShearEndpoint K a x (Real.sqrt W) j
  have hG (j : I × Fin 2) : MemLp (G j) 2 μ ∧ (∫ z, (G j z) ^ 2 ∂μ) ≤ V / 2 * ∑ i, (U j i) ^ 2 :=
    integral_sq_crossoverFreeShearLinearForm_le hq hδ hδ' hBulk hn hW c f (U j)
  have hSumY : (∑ t, ∫ z, (Y t z) ^ 2 ∂μ) ≤ (k : ℝ) * V * H ^ 2 :=
    sum_integral_sq_crossoverCoupledShearEndpoint_cyclic_le hq hδ hδ' hBulk hn hW a x hH hE
  have hSumG : (∑ t, ∫ z, (G t z) ^ 2 ∂μ) ≤
      (2 * k : ℝ) * (V / 2 * (R ^ 2 * ((∑ i, (u i) ^ 2) / (n + 1 : ℝ)))) := by
    calc
      _ ≤ ∑ _ : I × Fin 2, V / 2 * (R ^ 2 * ((∑ i, (u i) ^ 2) / (n + 1 : ℝ))) :=
        Finset.sum_le_sum fun t _ ↦ (hG t).2.trans
          (mul_le_mul_of_nonneg_left (hSq t) (by dsimp [V]; positivity))
      _ = _ := by simp [Fintype.card_prod, mul_comm k 2]
  simp only [hFactor]
  refine (integral_abs_scaled_sum_crossoverRegression_le μ Y G hY (fun j ↦ (hG j).1) hW).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add hSumY hSumG) (by positivity)

end NHBandPoisson
