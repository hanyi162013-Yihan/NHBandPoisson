module

public import NHBandPoisson.GaussianPrecisionDensity
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Exponentially tilting a centered nonsingular Gaussian by a linear
functional translates it by the covariance applied to that functional. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

theorem multivariateGaussian_zero_tilted_linear {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.PosDef) (v : I → ℝ) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) K
    μ.tilted (fun x ↦ v ⬝ᵥ x.ofLp) =
      μ.map (fun x ↦ x + WithLp.toLp 2 (K *ᵥ v)) := by
  intro μ
  let E := EuclideanSpace ℝ I
  let u := K *ᵥ v
  let c : E := WithLp.toLp 2 u
  let T (x : E) := v ⬝ᵥ x.ofLp
  let Q (x : E) := x.ofLp ⬝ᵥ (K⁻¹ *ᵥ x.ofLp)
  let b := Real.exp ((v ⬝ᵥ u) / 2)
  let M := μ.map (fun x ↦ x + c)
  let e : E ≃ᵐ (I → ℝ) := (MeasurableEquiv.toLp 2 (I → ℝ)).symm
  have hT₀ : Measurable (fun x : I → ℝ ↦ v ⬝ᵥ x) := by unfold dotProduct; fun_prop
  have hQ₀ : Measurable (fun x : I → ℝ ↦ x ⬝ᵥ (K⁻¹ *ᵥ x)) := by unfold dotProduct Matrix.mulVec; fun_prop
  have hT : Measurable T := hT₀.comp e.measurable
  have hQ : Measurable Q := hQ₀.comp e.measurable
  have hK₀ : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hu : K⁻¹ *ᵥ u = v := by
    unfold u
    rw [Matrix.mulVec_mulVec, K.nonsing_inv_mul hK₀, Matrix.one_mulVec]
  have hSym : K⁻¹ᵀ = K⁻¹ := Matrix.isHermitian_iff_isSymm.mp hK.inv.isHermitian
  have hQuad (x : E) : Q (x - c) = Q x - 2 * T x + (v ⬝ᵥ u) := by
    have hCross : u ⬝ᵥ (K⁻¹ *ᵥ x.ofLp) = T x := by
      rw [← Matrix.dotProduct_transpose_mulVec, hSym, hu, dotProduct_comm]
    unfold Q T
    change (x.ofLp - u) ⬝ᵥ (K⁻¹ *ᵥ (x.ofLp - u)) =
      (x.ofLp ⬝ᵥ (K⁻¹ *ᵥ x.ofLp)) - 2 * (v ⬝ᵥ x.ofLp) + (v ⬝ᵥ u)
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hu, hCross,
      dotProduct_comm x.ofLp v, dotProduct_comm u v]
    unfold T
    ring
  obtain ⟨C, hC, hμ⟩ := exists_multivariateGaussian_zero_eq_precisionDensity hK
  let f (x : E) := ENNReal.ofReal (C * Real.exp (-(Q x) / 2))
  let g (x : E) := ENNReal.ofReal (Real.exp (T x))
  let h (x : E) := f (x - c)
  have hf : Measurable f := (Real.measurable_exp.comp (hQ.neg.div_const 2)).const_mul C |>.ennreal_ofReal
  have hg : Measurable g := (Real.measurable_exp.comp hT).ennreal_ofReal
  have hh : Measurable h := hf.comp (measurable_id.sub_const c)
  change μ = volume.withDensity f at hμ
  have hPres : MeasurePreserving (fun x : E ↦ x + c) (volume : Measure E) volume :=
    measurePreserving_add_right _ c
  have hM : M = volume.withDensity h := by
    unfold M
    rw [hμ, show f = h ∘ (fun x : E ↦ x + c) by funext x; unfold h; simp]
    exact map_withDensity_comp_of_measurePreserving hPres hh
  have hFG (x : E) : f x * g x = ENNReal.ofReal b * h x := by
    unfold f g h
    rw [← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (show 0 ≤ b from (Real.exp_pos _).le)]
    congr 1
    unfold b
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add, hQuad]
    congr 2
    ring
  have hν : μ.withDensity g = ENNReal.ofReal b • M := by
    rw [hμ, ← withDensity_mul _ hf hg, hM, ← withDensity_smul _ hh]
    congr 1
    funext x
    exact hFG x
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff
    (continuous_id.add continuous_const).measurable.aemeasurable).mpr inferInstance
  have hZ₀ : (∫⁻ x, g x ∂μ) = ENNReal.ofReal b := by
    have he := congrArg (fun N : Measure E ↦ N univ) hν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at he
    exact he
  have hI : Integrable (fun x ↦ Real.exp (T x)) μ :=
    (integrable_toReal_of_lintegral_ne_top hg.aemeasurable (by rw [hZ₀]; exact ENNReal.ofReal_ne_top)).congr
      (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
  have hb : 0 < b := Real.exp_pos _
  have hZ : (∫ x, Real.exp (T x) ∂μ) = b := by
    rw [show g = fun x ↦ ENNReal.ofReal (Real.exp (T x)) from rfl, ←
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x ↦ (Real.exp_pos _).le)] at hZ₀
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (Real.exp_pos _).le) hb.le).mp hZ₀
  change μ.tilted T = M
  unfold Measure.tilted
  rw [hZ]
  have hCoeff : (fun x ↦ ENNReal.ofReal (Real.exp (T x) / b)) = ENNReal.ofReal b⁻¹ • g := by
    funext x
    change ENNReal.ofReal (Real.exp (T x) / b) = ENNReal.ofReal b⁻¹ * g x
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
  rw [hCoeff, withDensity_smul _ hg, hν, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le),
    inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one, one_smul]

end NHBandPoisson
