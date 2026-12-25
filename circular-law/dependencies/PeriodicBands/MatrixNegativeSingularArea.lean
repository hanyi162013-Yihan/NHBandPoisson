module

public import PeriodicBands.MatrixSingularLogDecomposition
public import PeriodicBands.MatrixSingularContinuity
public import EllipticLaw.Appendix.NonnegativeFiberBounds

/-! # Uniform planar square bounds for the actual empirical negative singular log

Monicity supplies the negative determinant bound. Positive singular logarithms
cost only the Frobenius second moment. No fourth moment or least-singular-value
hypothesis is used here.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem matrix_scalar_measurable : Measurable (fun z : ℂ => Matrix.scalar ι z) := by
  have he : (fun z : ℂ => Matrix.scalar ι z) = (fun z : ℂ => z • (1 : Matrix ι ι ℂ)) := by
    funext z
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.diagonal_apply, hij]
  rw [he]
  exact (continuous_id.smul continuous_const).measurable

theorem matrixNegativeSingularLog_measurable : Measurable (matrixNegativeSingularLog (ι := ι)) := by
  unfold matrixNegativeSingularLog
  exact (Finset.measurable_sum (Finset.univ : Finset (Fin (Fintype.card ι))) (fun i _ => negativeLog_measurable.comp (matrix_singular_measurable (ι := ι) (κ := ι) i))).div_const _

theorem matrixNegativeSingularLog_shift_square_bound
    (A : Matrix ι ι ℂ) (z : ℂ) (hz : characteristicDeterminant A z ≠ 0) :
    matrixNegativeSingularLog (Matrix.scalar ι z - A) ^ 2 ≤
      4 * ‖z‖ ^ 2 + 4 * matrixFrobeniusSq A / Fintype.card ι +
        2 * max 0 (-normalizedLogDet A z) ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := matrixNegativeSingularLog_square_bound (Matrix.scalar ι z - A) hz
  have hEnergy := div_le_div_of_nonneg_right
    (matrixFrobeniusSq_characteristic_shift_le A z) hN.le
  have hE : matrixFrobeniusSq (Matrix.scalar ι z - A) / Fintype.card ι ≤
      2 * ‖z‖ ^ 2 + 2 * matrixFrobeniusSq A / Fintype.card ι := by
    convert hEnergy using 1 <;> field_simp
  change matrixNegativeSingularLog (Matrix.scalar ι z - A) ^ 2 ≤
    2 * matrixFrobeniusSq (Matrix.scalar ι z - A) / Fintype.card ι +
      2 * max 0 (-normalizedLogDet A z) ^ 2 at h
  rw [show 2 * matrixFrobeniusSq (Matrix.scalar ι z - A) / Fintype.card ι =
    2 * (matrixFrobeniusSq (Matrix.scalar ι z - A) / Fintype.card ι) by ring] at h
  calc
    _ ≤ 2 * (2 * ‖z‖ ^ 2 + 2 * matrixFrobeniusSq A / Fintype.card ι) +
        2 * max 0 (-normalizedLogDet A z) ^ 2 :=
      h.trans (add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2)) (le_refl _))
    _ = _ := by ring

theorem matrixNegativeSingularLog_planar_square_bound (A : Matrix ι ι ℂ)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    IntegrableOn (fun z => matrixNegativeSingularLog (Matrix.scalar ι z - A) ^ 2) s ∧
      (∫ z in s, matrixNegativeSingularLog (Matrix.scalar ι z - A) ^ 2) ≤
        4 * (∫ z in s, ‖z‖ ^ 2) + volume.real s * (4 * matrixFrobeniusSq A / Fintype.card ι) +
          4 * Real.pi := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hNeg := negative_normalizedLogDet_planar_square_bound A
  have hNegInt := hNeg.1.mono_measure (Measure.restrict_le_self (s := s))
  have hNegBound : (∫ z in s, max 0 (-normalizedLogDet A z) ^ 2) ≤ 2 * Real.pi :=
    (integral_mono_measure (Measure.restrict_le_self (s := s)) (ae_of_all _ (fun _ => sq_nonneg _)) hNeg.1).trans hNeg.2
  have hMajor : IntegrableOn (fun z : ℂ => 4 * ‖z‖ ^ 2 + 4 * matrixFrobeniusSq A / Fintype.card ι +
      2 * max 0 (-normalizedLogDet A z) ^ 2) s :=
    ((hz2.const_mul 4).add (integrable_const _)).add (hNegInt.const_mul 2)
  have hMeas : Measurable (fun z : ℂ => matrixNegativeSingularLog (Matrix.scalar ι z - A) ^ 2) :=
    (matrixNegativeSingularLog_measurable (ι := ι) |>.comp ((matrix_scalar_measurable (ι := ι)).sub measurable_const)).pow_const 2
  have hAe : ∀ᵐ z ∂volume.restrict s,
      matrixNegativeSingularLog (Matrix.scalar ι z - A) ^ 2 ≤
        4 * ‖z‖ ^ 2 + 4 * matrixFrobeniusSq A / Fintype.card ι +
          2 * max 0 (-normalizedLogDet A z) ^ 2 :=
    (ae_restrict_of_ae (ae_characteristicDeterminant_ne_zero A)).mono
      (fun z hz => matrixNegativeSingularLog_shift_square_bound A z hz)
  have hi := hMajor.mono_nonneg hMeas.aestronglyMeasurable (ae_of_all _ (fun _ => sq_nonneg _)) hAe
  refine ⟨hi, ?_⟩
  have hInt := integral_mono_ae hi hMajor hAe
  have hFirst : IntegrableOn (fun z : ℂ => 4 * ‖z‖ ^ 2 + 4 * matrixFrobeniusSq A / Fintype.card ι) s :=
    (hz2.const_mul 4).add (integrable_const _)
  have hLast : IntegrableOn (fun z : ℂ => 2 * max 0 (-normalizedLogDet A z) ^ 2) s := hNegInt.const_mul 2
  have hZ : IntegrableOn (fun z : ℂ => 4 * ‖z‖ ^ 2) s := hz2.const_mul 4
  rw [integral_add hFirst hLast,
    integral_add hZ (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hInt
  change _ ≤ 4 * (∫ z in s, ‖z‖ ^ 2) + volume.real s * (4 * matrixFrobeniusSq A / Fintype.card ι) + _
  rw [Measure.real]
  linarith

theorem random_matrixNegativeSingularLog_planar_square_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hEnergy : Integrable (fun x => matrixFrobeniusSq (X x)) μ)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    Integrable (fun p : Ω × ℂ => matrixNegativeSingularLog (Matrix.scalar ι p.2 - X p.1) ^ 2)
      (μ.prod (volume.restrict s)) ∧
      (∫ p : Ω × ℂ, matrixNegativeSingularLog (Matrix.scalar ι p.2 - X p.1) ^ 2 ∂μ.prod (volume.restrict s)) ≤
        4 * (∫ z in s, ‖z‖ ^ 2) + volume.real s *
          (4 * (∫ x, matrixFrobeniusSq (X x) ∂μ) / Fintype.card ι) + 4 * Real.pi := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hShift : Measurable (fun p : Ω × ℂ => Matrix.scalar ι p.2 - X p.1) :=
    ((matrix_scalar_measurable (ι := ι)).comp measurable_snd).sub (hX.comp measurable_fst)
  have hMeas := (matrixNegativeSingularLog_measurable (ι := ι) |>.comp hShift).pow_const 2
  have hB : Integrable (fun x => 4 * (∫ z in s, ‖z‖ ^ 2) + volume.real s *
      (4 * matrixFrobeniusSq (X x) / Fintype.card ι) + 4 * Real.pi) μ :=
    ((integrable_const _).add (((hEnergy.const_mul 4).div_const _).const_mul _)).add (integrable_const _)
  have h := integrable_nonnegative_prod_of_integrable_fiber_bound μ (volume.restrict s)
    hMeas (fun _ => sq_nonneg _) _ hB
    (ae_of_all _ (fun x => matrixNegativeSingularLog_planar_square_bound (X x) s hs hz2))
  refine ⟨h.1, ?_⟩
  have hb := h.2
  have hVariable : Integrable (fun x => volume.real s * (4 * matrixFrobeniusSq (X x) / Fintype.card ι)) μ :=
    ((hEnergy.const_mul 4).div_const _).const_mul _
  have hFirst : Integrable (fun x => 4 * (∫ z in s, ‖z‖ ^ 2) + volume.real s *
      (4 * matrixFrobeniusSq (X x) / Fintype.card ι)) μ := (integrable_const _).add hVariable
  rw [integral_add hFirst (integrable_const _),
    integral_add (integrable_const _) hVariable,
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_const_mul, integral_div, integral_const_mul] at hb
  simpa only [Function.comp_def] using! hb

end PeriodicBands
