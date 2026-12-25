module

public import PeriodicBands.RealEntryLaw
public import EllipticLaw.Section4.RowMoments

/-! # Constant and original centered labels form an orthonormal row family

The coordinate laws can be different. Only their first two moments enter.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_row_coordinate_memLp (laws : ι → RealEntryLaw) (j : ι) :
    MemLp (fun x : ι → ℝ => (x j : ℂ)) 2 (Measure.pi (fun j => (laws j).law)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp (continuous_apply j)).aestronglyMeasurable).mpr
  have h := (measurePreserving_eval (fun j => (laws j).law) j).integrable_comp_of_integrable
    (laws j).square_integrable
  simpa only [Function.comp_def, Function.eval, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

theorem original_row_coordinate_mean (laws : ι → RealEntryLaw) (j : ι) :
    (∫ x : ι → ℝ, (x j : ℂ) ∂Measure.pi (fun j => (laws j).law)) = 0 := by
  rw [integral_complex_ofReal]
  have h := EllipticLaw.integral_comp_measurePreserving
    (measurePreserving_eval (fun j => (laws j).law) j) (g := fun x : ℝ => x) (by fun_prop)
  rw [h, (laws j).centered, Complex.ofReal_zero]

theorem original_row_coordinate_gram (laws : ι → RealEntryLaw) (j k : ι) :
    (∫ x : ι → ℝ, (x j : ℂ) * conj (x k : ℂ) ∂Measure.pi (fun j => (laws j).law)) =
      if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst k
    simp_rw [← EllipticLaw.norm_sq_as_mul_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_complex_ofReal]
    have h := EllipticLaw.integral_comp_measurePreserving
      (measurePreserving_eval (fun j => (laws j).law) j) (g := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [h, (laws j).variance]
    simp
  · have hi : iIndepFun (fun j (x : ι → ℝ) => x j) (Measure.pi (fun j => (laws j).law)) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hInd := (hi.indepFun hjk).comp Complex.continuous_ofReal.measurable
      Complex.continuous_ofReal.measurable
    have h := hInd.integral_mul_eq_mul_integral
      (original_row_coordinate_memLp laws j).aestronglyMeasurable
      (original_row_coordinate_memLp laws k).aestronglyMeasurable
    change (∫ x : ι → ℝ, (x j : ℂ) * (x k : ℂ) ∂Measure.pi (fun j => (laws j).law)) = _ at h
    simpa only [Function.comp_def, Complex.conj_ofReal, original_row_coordinate_mean, zero_mul, hjk, ite_false] using h

def originalRowLabel (a : Option ι) (x : ι → ℝ) : ℂ :=
  match a with
  | none => 1
  | some j => x j

theorem originalRowLabel_memLp (laws : ι → RealEntryLaw) (a : Option ι) :
    MemLp (originalRowLabel a) 2 (Measure.pi (fun j => (laws j).law)) := by
  cases a with
  | none => exact memLp_const _
  | some j => exact original_row_coordinate_memLp laws j

theorem originalRowLabel_gram_integrable (laws : ι → RealEntryLaw) (a b : Option ι) :
    Integrable (fun x => originalRowLabel a x * conj (originalRowLabel b x))
      (Measure.pi (fun j => (laws j).law)) :=
  EllipticLaw.complex_gram_integrable (originalRowLabel_memLp laws a) (originalRowLabel_memLp laws b)

theorem originalRowLabel_gram (laws : ι → RealEntryLaw) (a b : Option ι) :
    (∫ x, originalRowLabel a x * conj (originalRowLabel b x) ∂Measure.pi (fun j => (laws j).law)) =
      if a = b then 1 else 0 := by
  cases a with
  | none =>
    cases b with
    | none => simp [originalRowLabel]
    | some k => simpa [originalRowLabel, integral_conj] using congrArg conj (original_row_coordinate_mean laws k)
  | some j =>
    cases b with
    | none => simpa [originalRowLabel] using original_row_coordinate_mean laws j
    | some k => simpa [originalRowLabel] using original_row_coordinate_gram laws j k

end PeriodicBands
