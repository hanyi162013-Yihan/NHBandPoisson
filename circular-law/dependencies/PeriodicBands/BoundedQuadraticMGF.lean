module

public import PeriodicBands.DiagonalQuadraticMGF
public import PeriodicBands.OffDiagonalQuadraticMGF

/-! # The bounded quadratic exponential estimate (C.17)

The diagonal Hoeffding estimate and the proved selector/Gaussian off-diagonal
estimate are combined by the elementary exponential midpoint inequality.
This replaces the paper's Cauchy--Schwarz step at the cost of a larger constant.
No positive lower bound on coordinate variances is needed for this estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def centeredMatrixQuadratic {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) (H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, H i j * x i * x j) - ∑ i, H i i * ∫ y, y ^ 2 ∂μ i

theorem centeredMatrixQuadratic_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) (H : Matrix ι ι ℝ) (x : ι → ℝ) :
    centeredMatrixQuadratic μ H x = diagonalCenteredQuadratic μ H x +
      offDiagonalSum (fun i j => H i j * x i * x j) := by
  have hRow (i : ι) : (∑ j, H i j * x i * x j) = H i i * x i ^ 2 +
      ∑ j, if i = j then 0 else H i j * x i * x j := by
    have hTerm (j : ι) : H i j * x i * x j =
        (if i = j then H i i * x i ^ 2 else 0) + (if i = j then 0 else H i j * x i * x j) := by
      by_cases h : i = j
      · subst j; simp [pow_two, mul_assoc]
      · simp [h]
    conv_lhs => arg 2; ext j; rw [hTerm j]
    rw [Finset.sum_add_distrib]
    simp
  simp only [centeredMatrixQuadratic, diagonalCenteredQuadratic, offDiagonalSum, hRow,
    mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem exp_add_le_doubled_average (a b : ℝ) :
    Real.exp (a + b) ≤ (Real.exp (2 * a) + Real.exp (2 * b)) / 2 := by
  have h := sq_nonneg (Real.exp a - Real.exp b)
  rw [Real.exp_add]
  have ha : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [two_mul, Real.exp_add, pow_two]
  have hb : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [two_mul, Real.exp_add, pow_two]
  rw [ha, hb]
  nlinarith

theorem bounded_centered_quadratic_exponential_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef)
    (t : ℝ) (ht : 32 * M ^ 4 * t ^ 2 ≤ 1 / 4) :
    Integrable (fun x => Real.exp (t * centeredMatrixQuadratic μ H x)) (Measure.pi μ) ∧
    (∫ x, Real.exp (t * centeredMatrixQuadratic μ H x) ∂Measure.pi μ) ≤
      Real.exp (128 * M ^ 4 * t ^ 2 * H.trace) := by
  let D := diagonalCenteredQuadratic μ H
  let Z : (ι → ℝ) → ℝ := fun x => offDiagonalSum (fun i j => H i j * x i * x j)
  let F : (ι → ℝ) → ℝ := fun x => Real.exp (t * centeredMatrixQuadratic μ H x)
  let G : (ι → ℝ) → ℝ := fun x => (Real.exp ((2 * t) * D x) + Real.exp ((2 * t) * Z x)) / 2
  have hD := diagonal_quadratic_exponential_bound μ hM hBound H hH hIH (2 * t)
  have hZ := offDiagonal_quadratic_exponential_bound μ hM hBound hMean H hH hIH
    (2 * t) (by nlinarith [ht])
  have hGInt : Integrable G (Measure.pi μ) := (hD.1.add hZ.1).div_const 2
  have hPoint (x : ι → ℝ) : F x ≤ G x := by
    have h := exp_add_le_doubled_average (t * D x) (t * Z x)
    dsimp only [F, G]
    rw [centeredMatrixQuadratic_decomposition, mul_add]
    simpa only [G, D, Z, mul_assoc] using h
  have hFMeas : StronglyMeasurable F := by
    apply Continuous.stronglyMeasurable
    dsimp only [F, centeredMatrixQuadratic]
    fun_prop
  have hFInt : Integrable F (Measure.pi μ) := by
    apply hGInt.mono' hFMeas.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hPoint x
  refine ⟨hFInt, (integral_mono hFInt hGInt hPoint).trans ?_⟩
  have hTr := hH.trace_nonneg
  have hDsmall : (∫ x, Real.exp ((2 * t) * D x) ∂Measure.pi μ) ≤
      Real.exp (128 * M ^ 4 * t ^ 2 * H.trace) := by
    apply hD.2.trans
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (M ^ 2)) (sq_nonneg t)) hTr]
  have hZsmall : (∫ x, Real.exp ((2 * t) * Z x) ∂Measure.pi μ) ≤
      Real.exp (128 * M ^ 4 * t ^ 2 * H.trace) := by
    have hExp : 32 * M ^ 4 * (2 * t) ^ 2 * H.trace = 128 * M ^ 4 * t ^ 2 * H.trace := by ring
    simpa only [hExp] using hZ.2
  dsimp only [G]
  rw [integral_div, integral_add hD.1 hZ.1]
  linarith

end PeriodicBands
