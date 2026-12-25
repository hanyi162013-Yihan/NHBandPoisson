module

public import NHBandPoisson.GaussianMatrixMomentEnvelope

/-! Row and column bounds also control linear Gaussian exponential moments. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators ProbabilityTheory

namespace NHBandPoisson

theorem norm_rectangularEuclideanLinear_le_of_sum_abs {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hRow : ∀ i, ∑ j, |A i j| ≤ K) (hCol : ∀ j, ∑ i, |A i j| ≤ K) :
    ‖rectangularEuclideanLinear A‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  refine le_of_sq_le_sq ?_ (by positivity : 0 ≤ K * ‖x‖)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  have h (i : I) : (rectangularEuclideanLinear A x i) ^ 2 ≤ K * ∑ j, |A i j| * x j ^ 2 := by
    let u (j : J) := Real.sqrt |A i j|
    let v (j : J) := u j * |x j|
    have hU (j : J) : u j ^ 2 = |A i j| := Real.sq_sqrt (abs_nonneg _)
    have hV (j : J) : v j ^ 2 = |A i j| * x j ^ 2 := by unfold v; rw [mul_pow, hU, sq_abs]
    have hP (j : J) : u j * v j = |A i j| * |x j| := by unfold v; rw [← mul_assoc, ← pow_two, hU]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    simp only [hU, hV, hP] at hCS
    have hAbs : |rectangularEuclideanLinear A x i| ≤ ∑ j, |A i j| * |x j| := by
      rw [rectangularEuclideanLinear_apply, Matrix.mulVec, dotProduct]
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ A i j * x j) Finset.univ
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rw [sq_abs] at hSq
    exact hSq.trans (hCS.trans (mul_le_mul_of_nonneg_right (hRow i) (by positivity)))
  calc
    _ ≤ ∑ i, K * ∑ j, |A i j| * x j ^ 2 := Finset.sum_le_sum fun i _ ↦ h i
    _ = K * ∑ j, (∑ i, |A i j|) * x j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ K * (K * ∑ j, x j ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hCol j) (sq_nonneg _)
    _ = _ := by ring

theorem gaussianMatrixImage_exp_dual_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hCol : ∀ x, (∑ i, |(A *ᵥ x) i|) ≤ K * ∑ i, |x i|)
    (hRow : ∀ x, (∑ i, |(Aᵀ *ᵥ x) i|) ≤ K * ∑ i, |x i|)
    (L : EuclideanSpace ℝ I →L[ℝ] ℝ) :
    let μ := (stdGaussian (EuclideanSpace ℝ I)).map (rectangularEuclideanLinear A)
    Integrable (fun y ↦ Real.exp (L y)) μ ∧
      (∫ y, Real.exp (L y) ∂μ) ≤ Real.exp ((K ^ 2 / 2) * ‖L‖ ^ 2) := by
  intro μ
  let E := EuclideanSpace ℝ I
  let ν := stdGaussian E
  let T := rectangularEuclideanLinear A
  let F := L.comp T
  have hT : ‖T‖ ≤ K := norm_rectangularEuclideanLinear_le_of_sum_abs A hK
    (fun i ↦ sum_abs_matrix_col_le_of_sum_abs_mulVec_le Aᵀ hRow i)
    (sum_abs_matrix_col_le_of_sum_abs_mulVec_le A hCol)
  have hF : ‖F‖ ≤ ‖L‖ * K := (L.opNorm_comp_le T).trans
    (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
  have hMap : ν.map F = gaussianReal 0 (‖F‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal F]
    change gaussianReal ((stdGaussian E)[F]) (variance (fun x ↦ F x) (stdGaussian E)).toNNReal = _
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hLF : μ.map L = ν.map F := Measure.map_map L.continuous.measurable T.continuous.measurable
  have hI : Integrable Real.exp (μ.map L) := by
    rw [hLF, hMap]
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := (‖F‖ ^ 2).toNNReal) 1
  refine ⟨hI.comp_measurable L.continuous.measurable, ?_⟩
  rw [← integral_map L.continuous.measurable.aemeasurable Real.continuous_exp.measurable.aestronglyMeasurable,
    hLF, hMap]
  have hExp : (∫ x, Real.exp x ∂gaussianReal 0 (‖F‖ ^ 2).toNNReal) = Real.exp (‖F‖ ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖F‖ ^ 2).toNNReal)) (1 : ℝ)
    simpa only [mgf, id_eq, one_mul, mul_one, zero_mul, zero_add, one_pow, Real.coe_toNNReal _ (sq_nonneg _)] using h
  rw [hExp]
  exact Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hF 2) (by norm_num)).trans_eq (by ring))

end NHBandPoisson
