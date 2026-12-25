module

public import NHBandPoisson.PoissonDirectionPin

/-! Homogeneous test functions transfer the affine density to a Gaussian
representative of the projective line. This step also applies to test
functions depending on an arbitrary isometric embedding. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped ComplexConjugate NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] {p : J} {W : ℕ}


omit [DecidableEq J] in
theorem measurable_directionDensity (b : J → ℝ) :
    Measurable (fun t : (J → ℂ) × (J → ℂ) ↦ directionDensity W b t.1 t.2) := by
  unfold directionDensity directionLinear directionTotal gaussianRowAction
  fun_prop

omit [DecidableEq J] in
theorem directionDensity_smul (b : J → ℝ) (d : J → ℂ) (t : ℂ) (ht : t ≠ 0) (v : J → ℂ) :
    directionDensity W b d (t • v) = directionDensity W b d v := by
  have h : ‖t‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)
  have hT : directionTotal (t • v) = ‖t‖^2 * directionTotal v := by
    simp only [directionTotal,Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum]
  have hL : gaussianRowAction d (t • v) = t * gaussianRowAction d v := by
    simp only [gaussianRowAction,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  have hB : (∑ j, b j * ‖(t • v) j‖^2) = ‖t‖^2 * (∑ j,b j * ‖v j‖^2) := by
    simp only [Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  unfold directionDensity directionTilt directionAverage directionLinear
  rw [hB,hT,hL,norm_mul,mul_pow,mul_div_mul_left _ _ h,mul_div_mul_left _ _ h]

omit [Fintype J] in
theorem directionPoint_projective (p : J) (v : J → ℂ) (hp : v p ≠ 0) :
    directionPoint p (gaussianProjectiveCoordinate p v) = (v p)⁻¹ • v := by
  funext j
  by_cases hj : j=p
  · subst j
    simp [hp]
  · rw [show j = (⟨j,hj⟩ : RowOffPin p).val from rfl,directionPoint_free]
    simp [gaussianProjectiveCoordinate,div_eq_mul_inv,mul_comm]

theorem directionDensity_chart (p : J) (b : J → ℝ) (d : J → ℂ)
    {f : (J → ℂ) → ℝ≥0∞} (hf : Measurable f)
    (hdeg : ∀ t : ℂ, t ≠ 0 → ∀ v, f (t • v) = f v) :
    (∫⁻ v, directionDensity W b d v * f v ∂directionGaussian J) =
      gaussianProjectiveChartConstant (Fintype.card (RowOffPin p)) *
      ∫⁻ x, ENNReal.ofReal (directionChartMass x^(Fintype.card (RowOffPin p)+1)) *
        (directionDensity W b d (directionPoint p x) * f (directionPoint p x)) := by
  let H (v : J → ℂ) := directionDensity W b d v * f v
  have hm : Measurable H :=
    ((measurable_directionTilt b).mul (measurable_directionLinear d)).ennreal_ofReal.mul hf
  have he := lintegral_gaussianProjectiveCoordinate p (hm.comp (continuous_directionPoint p).measurable)
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I:=J)] with v hv
  change H v = H (directionPoint p (gaussianProjectiveCoordinate p v))
  unfold H
  rw [directionPoint_projective p v (hv p),directionDensity_smul b d _ (inv_ne_zero (hv p)),
    hdeg _ (inv_ne_zero (hv p))]

end NHBandPoisson

