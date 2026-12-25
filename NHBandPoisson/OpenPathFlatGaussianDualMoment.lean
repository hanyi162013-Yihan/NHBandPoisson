module

public import NHBandPoisson.OpenPathFlatGaussianCubeTail
public import NHBandPoisson.GaussianGradientExponentialMoment
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Coercivity of the exact open precision controls every Gaussian
linear exponential moment by the operator norm of the linear form. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace ProbabilityTheory

namespace NHBandPoisson

theorem openPathFlatGaussian_exp_dual_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (n : ℕ) (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :
    let μ := openPathFlatQuadraticIncrementLaw q 1 n
    let a := 2 * (1 - q) / 9
    Integrable (fun y ↦ Real.exp (L y)) μ ∧
      (∫ y, Real.exp (L y) ∂μ) ≤ Real.exp ((1 / (2 * a)) * ‖L‖ ^ 2) := by
  intro μ a
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let H := openPathFlatPrecision q n
  let v : E := (InnerProductSpace.toDual ℝ E).symm L
  let b := v.ofLp ⬝ᵥ (H⁻¹ *ᵥ v.ofLp)
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  have hH : H.PosDef := posDef_openPathFlatPrecision hq hq' n
  have hb : 0 ≤ b := by
    unfold b
    simpa only [star_trivial] using hH.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  have hμ : μ = multivariateGaussian (0 : E) H⁻¹ := by unfold μ openPathFlatQuadraticIncrementLaw; rw [inv_one, one_smul]
  let _ : IsGaussian μ := hμ ▸ inferInstance
  have hMean : (∫ x, L x ∂μ) = 0 := by
    rw [hμ]
    calc
      _ = L (∫ x, x ∂multivariateGaussian (0 : E) H⁻¹) := L.integral_comp_comm IsGaussian.integrable_id
      _ = _ := by rw [integral_id_multivariateGaussian, map_zero]
  have hVar : variance (fun x ↦ L x) μ = b := by
    rw [← covariance_self L.continuous.measurable.aemeasurable, hμ]
    have he : (L : E → ℝ) = fun x ↦ ⟪v,x⟫_ℝ :=
      funext fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
    rw [he, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hH.inv.posSemidef]
  have hMap : μ.map L = gaussianReal 0 b.toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal L, hMean, hVar]
  have hI : Integrable (fun x : ℝ ↦ Real.exp x) (gaussianReal 0 b.toNNReal) := by
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := b.toNNReal) 1
  have hB : b ≤ ‖L‖ ^ 2 / a := by
    have h := inverse_quadratic_le_of_coercive hH ha (openPathFlatPrecision_quadratic_ge hq hq'.le n) v.ofLp
    rw [← EuclideanSpace.real_norm_sq_eq, show ‖v‖ = ‖L‖ from (InnerProductSpace.toDual ℝ E).symm.norm_map L] at h
    exact h
  refine ⟨?_, ?_⟩
  · have hM : Integrable Real.exp (μ.map L) := hMap ▸ hI
    exact hM.comp_measurable L.continuous.measurable
  · rw [← integral_map L.continuous.measurable.aemeasurable Real.continuous_exp.measurable.aestronglyMeasurable, hMap]
    have he : (∫ x, Real.exp x ∂gaussianReal 0 b.toNNReal) = Real.exp (b / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := b.toNNReal)) (1 : ℝ)
      simpa only [mgf, id_eq, one_mul, mul_one, zero_mul, zero_add, one_pow, Real.coe_toNNReal _ hb] using h
    rw [he]
    exact Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right hB (by norm_num)).trans_eq (by
      field_simp [ha.ne']))

end NHBandPoisson
