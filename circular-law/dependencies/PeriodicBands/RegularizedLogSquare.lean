module

public import EllipticLaw.Appendix.RegularizedLogDetUpper
public import EllipticLaw.Appendix.RegularizedHeightContinuity

/-! # The regularized logarithm has a square moment under finite entry variance

The eigenvalue log-square inequality avoids an unnecessary fourth moment.
The centered-at-log(eta) square is bounded by normalized entry energy.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem regularizedLogDet_height_error_square_bound (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    (EllipticLaw.regularizedLogDet A η - Real.log η) ^ 2 ≤
      EllipticLaw.matrixFrobeniusSq A / (Fintype.card ι * η ^ 2) := by
  rw [EllipticLaw.regularizedLogDet_height_error_eq_sum A hη]
  have hScalar (i : ι) := EllipticLaw.regularized_scalar_log_identity
    ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) hη
  simp_rw [hScalar]
  have h := EllipticLaw.mean_half_log_one_add_square_le
    (fun i => (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i / η ^ 2)
    (fun i => div_nonneg ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) (sq_nonneg η))
  rw [← Finset.sum_div, EllipticLaw.gram_eigenvalues_sum_eq_frobeniusSq] at h
  exact h.trans_eq (by ring)

theorem regularizedLogDet_square_bound (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    EllipticLaw.regularizedLogDet A η ^ 2 ≤ 2 * Real.log η ^ 2 +
      2 * EllipticLaw.matrixFrobeniusSq A / (Fintype.card ι * η ^ 2) := by
  have h := regularizedLogDet_height_error_square_bound A hη
  rw [mul_div_assoc]
  nlinarith [sq_nonneg (EllipticLaw.regularizedLogDet A η - 2 * Real.log η)]

theorem regularizedLogDet_square_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hEnergy : Integrable (fun x => EllipticLaw.matrixFrobeniusSq (X x)) μ)
    {η : ℝ} (hη : 0 < η) : Integrable (fun x => EllipticLaw.regularizedLogDet (X x) η ^ 2) μ := by
  have hBound : Integrable (fun x => 2 * Real.log η ^ 2 +
      2 * EllipticLaw.matrixFrobeniusSq (X x) / (Fintype.card ι * η ^ 2)) μ :=
    (integrable_const _).add ((hEnergy.const_mul 2).div_const _)
  apply hBound.mono_nonneg
    ((((EllipticLaw.contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable).comp hX).pow_const 2).aestronglyMeasurable
    (ae_of_all μ (fun x => sq_nonneg _))
  exact ae_of_all μ (fun x => regularizedLogDet_square_bound (X x) hη)

end PeriodicBands
