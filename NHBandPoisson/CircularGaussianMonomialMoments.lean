module

public import NHBandPoisson.GinibreFeatureOrthonormal
public import NHBandPoisson.PoissonBoundedGaussianTranslation

/-! The mixed monomial moments used by the finite Gaussian determinant duality. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped NNReal ENNReal ComplexConjugate

namespace NHBandPoisson

private theorem unitCircularGaussian_monomial_weight (i j : ℕ) (z : ℂ) :
    (circularGaussianDensity (1/2) z).toReal • (z^i*conj (z^j)) =
      ((Real.sqrt (i.factorial:ℝ) * Real.sqrt (j.factorial:ℝ) : ℝ):ℂ) *
        (ginibreFeature i z * conj (ginibreFeature j z)) := by
  have hW : ginibreGaussianWeight z ^ 2 = Real.pi⁻¹ * Real.exp (-‖z‖^2) := by
    unfold ginibreGaussianWeight
    rw [div_pow,Real.sq_sqrt Real.pi_pos.le,← Real.exp_nat_mul]
    norm_num
    rw [show (2:ℝ)*(-‖z‖^2/2) = -‖z‖^2 by ring]
    ring
  have hS (m : ℕ) : ((Real.sqrt (m.factorial:ℝ):ℝ):ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos m)).ne' 
  rw [circularGaussianDensity_half,ENNReal.toReal_ofReal (by positivity),← hW,Complex.real_smul]
  unfold ginibreFeature
  rw [map_mul,Complex.conj_ofReal]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp [hS i,hS j]

theorem integrable_unitCircularGaussian_monomial (i j : ℕ) :
    Integrable (fun z : ℂ ↦ z^i*conj (z^j)) (circularGaussian (1/2)) := by
  have h : ∀ᵐ z : ℂ ∂volume, circularGaussianDensity (1/2) z < ⊤ := by
    filter_upwards with z
    rw [circularGaussianDensity_half]
    exact ENNReal.ofReal_lt_top
  rw [circularGaussian_eq_withDensity (by norm_num : (1/2:ℝ≥0) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_circularGaussianDensity _) h]
  simp_rw [unitCircularGaussian_monomial_weight]
  exact (integrable_ginibreFeature_mul_conj i j).const_mul _

theorem integral_unitCircularGaussian_monomial (i j : ℕ) :
    (∫ z : ℂ, z^i*conj (z^j) ∂circularGaussian (1/2)) =
      if i = j then (i.factorial:ℂ) else 0 := by
  have h : ∀ᵐ z : ℂ ∂volume, circularGaussianDensity (1/2) z < ⊤ := by
    filter_upwards with z
    rw [circularGaussianDensity_half]
    exact ENNReal.ofReal_lt_top
  rw [circularGaussian_eq_withDensity (by norm_num : (1/2:ℝ≥0) ≠ 0),
    integral_withDensity_eq_integral_toReal_smul (measurable_circularGaussianDensity _) h]
  simp_rw [unitCircularGaussian_monomial_weight]
  rw [integral_const_mul,integral_ginibreFeature_mul_conj]
  split_ifs with hEq
  · subst j
    rw [mul_one,← pow_two,Real.sq_sqrt (by positivity)]
    norm_cast
  · rw [mul_zero]

private theorem circularGaussian_map_unit_scale (σ : ℝ≥0) :
    (circularGaussian (1/2)).map (fun z : ℂ ↦ z*(Real.sqrt (2*(σ:ℝ)):ℂ)) =
      circularGaussian σ := by
  rw [circularGaussian_scaled_real_map]
  congr 1
  apply NNReal.coe_injective
  change (1/2:ℝ) * ((Real.sqrt (2*(σ:ℝ)))^2).toNNReal = σ
  rw [Real.sq_sqrt (by positivity),Real.coe_toNNReal _ (by positivity)]
  ring

private theorem circularGaussian_monomial_scale (i j : ℕ) (z : ℂ) (s : ℝ) :
    (z*(s:ℂ))^i*conj ((z*(s:ℂ))^j) =
      (s:ℂ)^(i+j)*(z^i*conj (z^j)) := by
  simp only [mul_pow,map_mul,Complex.conj_ofReal,map_pow,pow_add]
  ring

/-- Mixed moments of a circular Gaussian with component variance `σ`. -/
theorem integral_circularGaussian_monomial (σ : ℝ≥0) (i j : ℕ) :
    (∫ z : ℂ, z^i*conj (z^j) ∂circularGaussian σ) =
      if i = j then (i.factorial:ℂ)*(2*(σ:ℝ):ℂ)^i else 0 := by
  let s := Real.sqrt (2*(σ:ℝ))
  let f (z : ℂ) := z^i*conj (z^j)
  have hf : Continuous f := (continuous_id.pow _).mul (Complex.continuous_conj.comp (continuous_id.pow _))
  have hM : Measurable (fun z : ℂ ↦ z*(s:ℂ)) := measurable_id.mul_const _
  change (∫ z, f z ∂circularGaussian σ) = _
  rw [← circularGaussian_map_unit_scale σ,integral_map hM.aemeasurable hf.aestronglyMeasurable]
  simp_rw [f,circularGaussian_monomial_scale]
  rw [integral_const_mul,integral_unitCircularGaussian_monomial]
  split_ifs with hEq
  · subst j
    rw [show i+i = 2*i by omega,pow_mul,← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity),mul_comm,Complex.ofReal_mul,Complex.ofReal_ofNat]
  · rw [mul_zero]

theorem integrable_circularGaussian_monomial (σ : ℝ≥0) (i j : ℕ) :
    Integrable (fun z : ℂ ↦ z^i*conj (z^j)) (circularGaussian σ) := by
  let s := Real.sqrt (2*(σ:ℝ))
  let f (z : ℂ) := z^i*conj (z^j)
  have hf : Continuous f := (continuous_id.pow _).mul (Complex.continuous_conj.comp (continuous_id.pow _))
  have hM : Measurable (fun z : ℂ ↦ z*(s:ℂ)) := measurable_id.mul_const _
  change Integrable f (circularGaussian σ)
  rw [← circularGaussian_map_unit_scale σ,integrable_map_measure hf.aestronglyMeasurable hM.aemeasurable]
  change Integrable (fun z : ℂ ↦ (z*(s:ℂ))^i*conj ((z*(s:ℂ))^j)) (circularGaussian (1/2))
  simp_rw [circularGaussian_monomial_scale]
  exact (integrable_unitCircularGaussian_monomial i j).const_mul _

end NHBandPoisson
