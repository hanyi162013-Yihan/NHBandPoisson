module

public import EllipticLaw.Section4.RowMoments

/-! # Constant and original centered labels form an orthonormal row family

The coordinate laws can be different. Only their first two moments enter.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw.Section4
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem complex_row_coordinate_memLp (laws : ι → CenteredUnitLaw) (j : ι) :
    MemLp (fun x : ι → ℂ => x j) 2 (Measure.pi (fun j => (laws j).law)) := by
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurePreserving_eval (fun j => (laws j).law) j).measurable.aemeasurable).mp
      (by rw [(measurePreserving_eval (fun j => (laws j).law) j).map_eq]; exact (laws j).memLp)

theorem complex_row_coordinate_mean (laws : ι → CenteredUnitLaw) (j : ι) :
    (∫ x : ι → ℂ, x j ∂Measure.pi (fun j => (laws j).law)) = 0 := by
  have h := EllipticLaw.integral_comp_measurePreserving
    (measurePreserving_eval (fun j => (laws j).law) j) (g := fun x : ℂ => x) (by fun_prop)
  exact h.trans (laws j).centered

theorem complex_row_coordinate_gram (laws : ι → CenteredUnitLaw) (j k : ι) :
    (∫ x : ι → ℂ, x j * conj (x k) ∂Measure.pi (fun j => (laws j).law)) =
      if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst k
    simp_rw [← EllipticLaw.norm_sq_as_mul_conj]
    rw [integral_complex_ofReal]
    have h := EllipticLaw.integral_comp_measurePreserving
      (measurePreserving_eval (fun j => (laws j).law) j) (g := fun x : ℂ => ‖x‖ ^ 2) (by fun_prop)
    rw [h, (laws j).variance]
    simp
  · have hi : iIndepFun (fun j (x : ι → ℂ) => x j) (Measure.pi (fun j => (laws j).law)) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hInd := (hi.indepFun hjk).comp measurable_id Complex.continuous_conj.measurable
    have h := hInd.integral_mul_eq_mul_integral
      (complex_row_coordinate_memLp laws j).aestronglyMeasurable
      ((Complex.continuous_conj.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable)
    simpa only [Function.comp_def, Pi.mul_apply, id_eq, integral_conj, complex_row_coordinate_mean,
      map_zero, zero_mul, hjk, ite_false] using h

def complexRowLabel (a : Option ι) (x : ι → ℂ) : ℂ :=
  match a with
  | none => 1
  | some j => x j

theorem complexRowLabel_memLp (laws : ι → CenteredUnitLaw) (a : Option ι) :
    MemLp (complexRowLabel a) 2 (Measure.pi (fun j => (laws j).law)) := by
  cases a with
  | none => exact memLp_const _
  | some j => exact complex_row_coordinate_memLp laws j

theorem complexRowLabel_gram_integrable (laws : ι → CenteredUnitLaw) (a b : Option ι) :
    Integrable (fun x => complexRowLabel a x * conj (complexRowLabel b x))
      (Measure.pi (fun j => (laws j).law)) :=
  EllipticLaw.complex_gram_integrable (complexRowLabel_memLp laws a) (complexRowLabel_memLp laws b)

theorem complexRowLabel_gram (laws : ι → CenteredUnitLaw) (a b : Option ι) :
    (∫ x, complexRowLabel a x * conj (complexRowLabel b x) ∂Measure.pi (fun j => (laws j).law)) =
      if a = b then 1 else 0 := by
  cases a with
  | none =>
    cases b with
    | none => simp [complexRowLabel]
    | some k => simpa [complexRowLabel, integral_conj] using congrArg conj (complex_row_coordinate_mean laws k)
  | some j =>
    cases b with
    | none => simpa [complexRowLabel] using complex_row_coordinate_mean laws j
    | some k => simpa [complexRowLabel] using complex_row_coordinate_gram laws j k

end PeriodicBands
