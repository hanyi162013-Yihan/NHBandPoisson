module

public import NHBandPoisson.CrossoverCoupledShearSingleCorrection
public import NHBandPoisson.CrossoverFreeShearProductVariance

/-! When the other two factors are distinct coordinates of a higher
free row, their product has the cancellation needed for one correction. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k h n : ℕ}
local notation "I[" k "]" => Fin k × Fin 2
local notation "J" => Fin (n + 1)
local notation "Z[" k "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)

theorem integral_abs_crossoverCoupledShearSingleCorrection_higherRow_le
    {q δ W H D : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hk : 0 < k) (hn : 1 ≤ n) (hW : 0 < W) (hH : 0 ≤ H) (hD : 0 < D)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k)
    (hE : ∀ i, ‖ginibreFrameClosingRowWeight a x i‖ ≤ H)
    (hInv : ‖(ginibreFrameMeanWeight (ginibreFrameClosingRowWeight a x))⁻¹‖ ≤ D)
    (e : J → J) (f g : Equiv.Perm J) (b : I[k]) (c d : I[h]) (hcd : c ≠ d) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let μ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
    let ν := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := h) K)
    let F (z : Z[k] × Z[h]) := ∑ i,
      crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z.1 (e i) b *
      ((Real.sqrt W * crossoverUnrestrictedShearComponents z.2 c (f i)) *
        (Real.sqrt W * crossoverUnrestrictedShearComponents z.2 d (g i)))
    let V := (12 / δ ^ 2) ^ 2
    let R := V * H / (3 / 2 * (D ^ 2)⁻¹)
    (∫ z, |F z / Real.sqrt W| ∂μ.prod ν) ≤
      ((k : ℝ) * V * H ^ 2 + (2 * k : ℝ) * ((V / 2) ^ 2 * R ^ 2)) / (2 * Real.sqrt W) := by
  intro K μ ν F V R
  let E := ginibreFrameClosingRowWeight a x
  let T (i : J) := gaussianComplexMatrixRealification
    ((Real.sqrt (n + 1 : ℝ) : ℂ) • crossoverShearSiteRegression K E i)
  let Y (j : I[k]) (z : Z[k]) := crossoverCoupledShearEndpoint a x (Real.sqrt W) z j
  let U (j : I[k]) (i : J) := T (e i) b j
  let X (i : J) (z : Z[h]) := (Real.sqrt W * crossoverUnrestrictedShearComponents z c (f i)) *
    (Real.sqrt W * crossoverUnrestrictedShearComponents z d (g i))
  let G (j : I[k]) (z : Z[h]) := ∑ i, U j i * X i z
  let _ : IsProbabilityMeasure μ := by unfold μ gaussianProperComplex; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν gaussianProperComplex; infer_instance
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hSolve (z : Z[k]) (i : J) (j : I[k]) :
      crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z i j = ∑ t, T i j t * Y t z :=
    crossoverCoupledShear_site_sub_eq_regression K hK a x (Real.sqrt W) z i j
  have hCoeff (i : J) (j : I[k]) : |U j i| ≤ R / Real.sqrt (n + 1 : ℝ) := by
    dsimp only [R, V]
    rw [div_div]
    exact abs_crossoverCoupledShearRegression_entry_le hq hδ hδ' hBulk hk hn hW hH hD
      a x hE hInv (e i) b j
  have hSq (j : I[k]) : (∑ i, (U j i) ^ 2) ≤ R ^ 2 := by
    have h := sum_sq_crossoverCubicRegressionWeightedCoefficient_le (U j) (fun _ ↦ 1)
      (fun i ↦ by simpa only [Nat.cast_succ] using hCoeff i j)
    simpa [div_self (by positivity : (n + 1 : ℝ) ≠ 0)] using h
  have hFactor (z : Z[k] × Z[h]) : F z = ∑ j, Y j z.1 * G j z.2 := by
    change (∑ i, crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z.1 (e i) b * X i z.2) = _
    simp_rw [hSolve, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold G
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold U; ring
  have hY (j : I[k]) : MemLp (Y j) 2 μ :=
    memLp_crossoverCoupledShearEndpoint K a x (Real.sqrt W) j
  have hG (j : I[k]) : MemLp (G j) 2 ν ∧
      (∫ z, (G j z) ^ 2 ∂ν) ≤ (V / 2) ^ 2 * ∑ i, (U j i) ^ 2 :=
    integral_sq_crossoverFreeShearProductForm_le hq hδ hδ' hBulk hn hW c d hcd f g (U j)
  have hSumY : (∑ t, ∫ z, (Y t z) ^ 2 ∂μ) ≤ (k : ℝ) * V * H ^ 2 :=
    sum_integral_sq_crossoverCoupledShearEndpoint_cyclic_le hq hδ hδ' hBulk hn hW a x hH hE
  have hSumG : (∑ t, ∫ z, (G t z) ^ 2 ∂ν) ≤ (2 * k : ℝ) * ((V / 2) ^ 2 * R ^ 2) := by
    calc
      _ ≤ ∑ _ : I[k], (V / 2) ^ 2 * R ^ 2 := Finset.sum_le_sum fun t _ ↦
        (hG t).2.trans (mul_le_mul_of_nonneg_left (hSq t) (sq_nonneg _))
      _ = _ := by simp [Fintype.card_prod, mul_comm k 2]
  simp only [hFactor]
  refine (integral_abs_scaled_sum_crossoverRegression_le (μ.prod ν) (fun t z ↦ Y t z.1)
    (fun t z ↦ G t z.2) (fun t ↦ (hY t).comp_fst ν) (fun t ↦ (hG t).1.comp_snd μ) hW).trans ?_
  have hProdY (t : I[k]) : (∫ z : Z[k] × Z[h], (Y t z.1) ^ 2 ∂μ.prod ν) = ∫ z, (Y t z) ^ 2 ∂μ := by
    rw [integral_fun_fst (μ := μ) (ν := ν) (fun z ↦ (Y t z) ^ 2), probReal_univ, one_smul]
  have hProdG (t : I[k]) : (∫ z : Z[k] × Z[h], (G t z.2) ^ 2 ∂μ.prod ν) = ∫ z, (G t z) ^ 2 ∂ν := by
    rw [integral_fun_snd (μ := μ) (ν := ν) (fun z ↦ (G t z) ^ 2), probReal_univ, one_smul]
  simp only [hProdY, hProdG]
  exact div_le_div_of_nonneg_right (add_le_add hSumY hSumG) (by positivity)

end NHBandPoisson
