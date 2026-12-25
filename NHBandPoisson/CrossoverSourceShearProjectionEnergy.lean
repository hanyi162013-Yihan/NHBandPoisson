module

public import NHBandPoisson.CrossoverCoupledShearHigherRow

/-! The actual terminal shear projection costs bounded total square
energy in standardized coordinates on a bounded invertible tube. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k n : ℕ}
local notation "J" => Fin (n + 1)
local notation "I" => Fin k × Fin 2
local notation "Z" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)

set_option maxHeartbeats 2500000 in
theorem sum_integral_sq_crossoverSourceShearProjection_le
    {q δ W H D : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hk : 0 < k) (hn : 1 ≤ n) (hW : 0 < W) (hH : 0 ≤ H) (hD : 0 < D)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k)
    (hE : ∀ i, ‖ginibreFrameClosingRowWeight a x i‖ ≤ H)
    (hInv : ‖(ginibreFrameMeanWeight (ginibreFrameClosingRowWeight a x))⁻¹‖ ≤ D) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let μ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
    let V := (12 / δ^2)^2
    let R := V * H / (3 / 2 * (D^2)⁻¹)
    (∀ i : J, ∀ b : I, Integrable (fun z : Z ↦
      (crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z i b)^2) μ) ∧
      (∑ i : J, ∑ b : I, ∫ z : Z,
        (crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z i b)^2 ∂μ) ≤
          (2 * (k : ℝ))^2 * R^2 * ((k : ℝ) * V * H^2) := by
  intro K μ V R
  let E := ginibreFrameClosingRowWeight a x
  let A (i : J) := gaussianComplexMatrixRealification
    ((Real.sqrt (n + 1 : ℝ) : ℂ) • crossoverShearSiteRegression K E i)
  let Y (b : I) (z : Z) := crossoverCoupledShearEndpoint a x (Real.sqrt W) z b
  let C (i : J) (b : I) (z : Z) := crossoverCoupledShearSiteCorrection K a x (Real.sqrt W) z i b
  let L := (n + 1 : ℝ)
  let c := (2 * (k : ℝ))
  have hL : 0 < L := by unfold L; positivity
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hEq (i : J) (b : I) (z : Z) : C i b z = ∑ d : I, A i b d * Y d z :=
    crossoverCoupledShear_site_sub_eq_regression K hK a x (Real.sqrt W) z i b
  have hA (i : J) (b d : I) : |A i b d| ≤ R / Real.sqrt L := by
    dsimp only [R, V, L]
    rw [div_div]
    exact abs_crossoverCoupledShearRegression_entry_le hq hδ hδ' hBulk hk hn hW hH hD a x hE hInv i b d
  have hR : 0 ≤ R := by unfold R V; positivity
  have hY (b : I) : MemLp (Y b) 2 μ := memLp_crossoverCoupledShearEndpoint K a x (Real.sqrt W) b
  have hYL (b : I) : Integrable (fun z ↦ (Y b z)^2) μ :=
    (memLp_two_iff_integrable_sq (hY b).aestronglyMeasurable).mp (hY b)
  have hEL : (∑ b : I, ∫ z, (Y b z)^2 ∂μ) ≤ (k : ℝ) * V * H^2 :=
    sum_integral_sq_crossoverCoupledShearEndpoint_cyclic_le hq hδ hδ' hBulk hn hW a x hH hE
  have hCL (i : J) (b : I) : Integrable (fun z ↦ (C i b z)^2) μ := by
    have hf : MemLp (C i b) 2 μ := by
      rw [funext (hEq i b)]
      exact memLp_finsetSum _ fun d _ ↦ (hY d).const_mul _
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hProd (i : J) (b : I) (z : Z) :
      (C i b z)^2 ≤ (c * (R / Real.sqrt L)^2) * ∑ d, (Y d z)^2 := by
    rw [hEq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      _ ≤ ∑ _d : I, (R / Real.sqrt L)^2 := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [← sq_abs (A i b d)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hA i b d) 2
      _ = _ := by simp [c, Fintype.card_prod, nsmul_eq_mul, mul_comm (k : ℝ) 2]
  have hBound (i : J) (b : I) : (∫ z, (C i b z)^2 ∂μ) ≤
      (c * (R / Real.sqrt L)^2) * ((k : ℝ) * V * H^2) := by
    refine (integral_mono (hCL i b)
      ((integrable_finsetSum _ fun d _ ↦ hYL d).const_mul _) (hProd i b)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ (fun d _ ↦ hYL d)]
    exact mul_le_mul_of_nonneg_left hEL (by unfold c; positivity)
  refine ⟨hCL, (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun b _ ↦ hBound i b).trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
  rw [div_pow, Real.sq_sqrt hL.le]
  change L * ((k : ℝ) * 2 * (c * (R^2 / L) * ((k : ℝ) * V * H^2))) = _
  unfold c
  field_simp [hL.ne']

end NHBandPoisson
