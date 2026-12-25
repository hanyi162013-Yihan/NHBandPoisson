module

public import NHBandPoisson.SchurFlagGaussianRow

/-! The row regression identities assemble into the conditional law of
independent supported Gaussian rows. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix BigOperators NNReal ENNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def gaussianConstraintFreeMeasure (σ : ℝ≥0)
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (s : I → ℂ) : Measure (J → ℂ) :=
  let a : I ⊕ J → ℂ := gaussianConstraintPivotShift S s
  let c := ENNReal.ofReal (((2 * Real.pi * (σ : ℝ))⁻¹ ^ Fintype.card (I ⊕ J)) / ‖S.det‖ ^ 2)
  c • volume.withDensity (fun y ↦
    ENNReal.ofReal (Real.exp (-directionLengthSq (constraintKernelGraph B *ᵥ y + a) / (2 * (σ : ℝ)))))

theorem map_gaussianConstraintFreeMeasure {σ : ℝ≥0} (hσ : 0 < σ)
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (hS : S.det ≠ 0) (s : I → ℂ) :
    let C := constraintPivotMatrix S (S * B)
    let G := constraintKernelGraph B
    let P := kernelCoordinateProjection G
    let a : I ⊕ J → ℂ := gaussianConstraintPivotShift S s
    let u := gaussianConstraintLift C s
    (gaussianConstraintFreeMeasure σ S B s).map (fun y ↦ G *ᵥ y + a) =
      gaussianConstraintRowDensity σ C s •
        (Measure.pi (fun _ : I ⊕ J ↦ circularGaussian σ)).map (fun x ↦ P *ᵥ x + u) := by
  intro C G P a u
  let f (y : J → ℂ) := G *ᵥ y + a
  let g (x : I ⊕ J → ℂ) := P *ᵥ x + u
  let h (y : J → ℂ) := ENNReal.ofReal
    (Real.exp (-directionLengthSq (f y) / (2 * (σ : ℝ))))
  have hf : Measurable f := ((continuous_const.matrix_mulVec continuous_id).add continuous_const).measurable
  have hg : Measurable g := ((continuous_const.matrix_mulVec continuous_id).add continuous_const).measurable
  have hh : Measurable h := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      (((continuous_directionLengthSq.measurable.comp hf).neg).div_const _))
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hf, lintegral_smul_measure, lintegral_map hF hg]
  change (∫⁻ y, F (f y) ∂gaussianConstraintFreeMeasure σ S B s) = _
  unfold gaussianConstraintFreeMeasure
  rw [lintegral_smul_measure]
  change _ • (∫⁻ y, (F ∘ f) y ∂volume.withDensity h) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hh (hF.comp hf)]
  exact lintegral_gaussianConstraintRow_normalized hσ S B hS s hF

private theorem pi_smul_finite_factors {R : Type*} [Fintype R] {A : R → Type*}
    [∀ r, MeasurableSpace (A r)] (μ : ∀ r, Measure (A r))
    [∀ r, IsFiniteMeasure (μ r)] (c : R → ℝ≥0∞) (hc : ∀ r, c r ≠ ∞) :
    Measure.pi (fun r ↦ c r • μ r) = (∏ r, c r) • Measure.pi μ := by
  have (r : R) : IsFiniteMeasure (c r • μ r) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (hc r).lt_top (measure_lt_top _ _)⟩
  refine Measure.pi_eq (μ := fun r ↦ c r • μ r) (fun s _ ↦ ?_)
  rw [Measure.smul_apply,Measure.pi_pi,smul_eq_mul]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

/-- For a family of independent rows, the Schur fibre law is the product
of the row-action densities times the product of affine Gaussian laws. -/
theorem map_gaussianConstraintFreeMeasures {R : Type*} [Fintype R]
    {J : R → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
    {σ : ℝ≥0} (hσ : 0 < σ)
    (S : R → Matrix I I ℂ) (B : ∀ r, Matrix I (J r) ℂ)
    (hS : ∀ r, (S r).det ≠ 0) (s : R → I → ℂ) :
    let C (r : R) := constraintPivotMatrix (S r) (S r * B r)
    let G (r : R) := constraintKernelGraph (B r)
    let P (r : R) := kernelCoordinateProjection (G r)
    let a (r : R) : I ⊕ J r → ℂ := gaussianConstraintPivotShift (S r) (s r)
    let u (r : R) := gaussianConstraintLift (C r) (s r)
    (Measure.pi (fun r ↦ gaussianConstraintFreeMeasure σ (S r) (B r) (s r))).map
      (fun (y : ∀ r, J r → ℂ) r ↦ G r *ᵥ y r + a r) =
    (∏ r, gaussianConstraintRowDensity σ (C r) (s r)) •
      (Measure.pi (fun r ↦ Measure.pi (fun _ : I ⊕ J r ↦ circularGaussian σ))).map
        (fun (x : ∀ r, I ⊕ J r → ℂ) r ↦ P r *ᵥ x r + u r) := by
  intro C G P a u
  let μ (r : R) := gaussianConstraintFreeMeasure σ (S r) (B r) (s r)
  let ν (r : R) := Measure.pi (fun _ : I ⊕ J r ↦ circularGaussian σ)
  let c (r : R) := gaussianConstraintRowDensity σ (C r) (s r)
  let f (r : R) (y : J r → ℂ) := G r *ᵥ y + a r
  let g (r : R) (x : I ⊕ J r → ℂ) := P r *ᵥ x + u r
  have hf (r : R) : Measurable (f r) :=
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const).measurable
  have hg (r : R) : Measurable (g r) :=
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const).measurable
  have hc (r : R) : c r ≠ ∞ := ENNReal.ofReal_ne_top
  have h (r : R) : (μ r).map (f r) = c r • (ν r).map (g r) :=
    map_gaussianConstraintFreeMeasure hσ (S r) (B r) (hS r) (s r)
  have (r : R) : IsFiniteMeasure ((ν r).map (g r)) := inferInstance
  have (r : R) : IsFiniteMeasure ((μ r).map (f r)) := by
    rw [h r]
    refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (hc r).lt_top (measure_lt_top _ _)
  change (Measure.pi μ).map (fun y r ↦ f r (y r)) =
    (∏ r, c r) • (Measure.pi ν).map (fun x r ↦ g r (x r))
  rw [Measure.pi_map_pi (fun r ↦ (hf r).aemeasurable),
    Measure.pi_map_pi (fun r ↦ (hg r).aemeasurable)]
  simp_rw [h]
  exact pi_smul_finite_factors _ c hc

end NHBandPoisson
