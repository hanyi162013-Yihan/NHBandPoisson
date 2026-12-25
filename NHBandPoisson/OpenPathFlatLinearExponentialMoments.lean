module

public import NHBandPoisson.OpenPathFlatBoundaryTilt

/-! The Gaussian tilt partition is explicit and bounded uniformly when
the coefficient vector has bounded absolute sum. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace

namespace NHBandPoisson

theorem openPathFlatGaussian_linearExpMoment {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (v : Fin (n + 1) → ℝ) (t : ℝ) :
    let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    Integrable (fun x ↦ Real.exp (t * (v ⬝ᵥ x))) μ ∧
      (∫ x, Real.exp (t * (v ⬝ᵥ x)) ∂μ) =
        Real.exp ((v ⬝ᵥ ((openPathFlatPrecision q n)⁻¹ *ᵥ v)) * t ^ 2 / 2) := by
  intro μ
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let N := openPathFlatQuadraticIncrementLaw q 1 n
  let A := (openPathFlatPrecision q n)⁻¹
  let u : E := WithLp.toLp 2 v
  let T := innerSL ℝ u
  let S (x : Fin (n + 1) → ℝ) := v ⬝ᵥ x
  let b := v ⬝ᵥ (A *ᵥ v)
  let f (x : ℝ) := Real.exp (t * x)
  have hA := (posDef_openPathFlatPrecision hq hq' n).inv.posSemidef
  have hN : N = multivariateGaussian (0 : E) A := by
    unfold N openPathFlatQuadraticIncrementLaw
    rw [inv_one, one_smul]
  have hMean : (∫ x, T x ∂N) = 0 := by
    rw [hN, show (∫ x, T x ∂multivariateGaussian (0 : E) A) =
      T (∫ x, x ∂multivariateGaussian (0 : E) A) from T.integral_comp_comm IsGaussian.integrable_id]
    rw [integral_id_multivariateGaussian, map_zero]
  have hVar : variance (fun x ↦ T x) N = b := by
    rw [hN, ← covariance_self T.continuous.measurable.aemeasurable]
    change cov[fun x ↦ ⟪u,x⟫_ℝ, fun x ↦ ⟪u,x⟫_ℝ; multivariateGaussian (0 : E) A] = _
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hA]
  have hb : 0 ≤ b := by
    unfold b
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  have hT : ∀ x : E, S x.ofLp = T x := by
    intro x
    change v ⬝ᵥ x.ofLp = ⟪u,x⟫_ℝ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hS : Measurable S := by unfold S dotProduct; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hQ : μ.map S = gaussianReal 0 b.toNNReal := by
    change (N.map (fun x ↦ x.ofLp)).map S = _
    rw [Measure.map_map hS (by fun_prop), show S ∘ (fun x : E ↦ x.ofLp) = T from funext hT]
    rw [hN] at hMean hVar ⊢
    rw [IsGaussian.map_eq_gaussianReal T, hMean, hVar]
  refine ⟨?_, ?_⟩
  · change Integrable (f ∘ S) μ
    apply (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).mp
    rw [hQ]
    exact integrable_exp_mul_gaussianReal t
  · change (∫ x, f (S x) ∂μ) = _
    rw [← integral_map hS.aemeasurable hf.aestronglyMeasurable, hQ]
    change mgf id (gaussianReal 0 b.toNNReal) t = _
    simp only [mgf_id_gaussianReal, zero_mul, zero_add, Real.coe_toNNReal _ hb, b, A]

theorem exists_openPathFlatGaussian_linearExpMoment_le {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ B > (0 : ℝ), ∀ {n : ℕ} (v : Fin (n + 1) → ℝ) (t : ℝ),
      let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
      let S := ∑ i, |v i|
      (∫ x, Real.exp (t * (v ⬝ᵥ x)) ∂μ) ≤ Real.exp (B * S ^ 2 * t ^ 2 / 2) := by
  obtain ⟨B, hB, hBound⟩ := exists_sum_abs_openPathFlatPrecision_inv_mulVec_le hq hq'
  refine ⟨B, hB, ?_⟩
  intro n v t μ S
  let A := (openPathFlatPrecision q n)⁻¹
  have hv (i : Fin (n + 1)) : |v i| ≤ S :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)
  have hForm : v ⬝ᵥ (A *ᵥ v) ≤ B * S ^ 2 := by
    change ∑ i, v i * (A *ᵥ v) i ≤ _
    calc
      _ ≤ ∑ i, S * |(A *ᵥ v) i| := by
        apply Finset.sum_le_sum
        intro i _
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _))
      _ = S * ∑ i, |(A *ᵥ v) i| := by rw [Finset.mul_sum]
      _ ≤ S * (B * S) := mul_le_mul_of_nonneg_left (hBound n v) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = _ := by ring
  rw [(openPathFlatGaussian_linearExpMoment (by linarith only [hq]) (by linarith only [hq']) v t).2]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hForm (sq_nonneg _)) (by norm_num))

end NHBandPoisson
