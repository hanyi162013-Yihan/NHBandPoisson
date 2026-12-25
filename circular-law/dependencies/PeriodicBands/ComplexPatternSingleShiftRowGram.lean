module

public import PeriodicBands.ComplexRowOrthonormalLabels
public import EllipticLaw.Section4.ScalarEntryMoments

/-! # The exact affine row Gram is diagonal whenever the deterministic row shift has at most one nonzero column -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem complex_pattern_single_shift_affine_row_memLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (laws : ι → CenteredUnitLaw) (b c : ι → ℂ) (j : ι) :
    MemLp (fun x : ι → ℂ => b j + c j * x j) 2 ((Measure.pi (fun j => (laws j).law))) :=
  (memLp_const _).add ((complex_row_coordinate_memLp laws j).const_mul _)

theorem complex_pattern_single_shift_affine_row_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (laws : ι → CenteredUnitLaw) (diag : ι) (b c : ι → ℂ)
    (hOff : ∀ j, j ≠ diag → b j = 0) (j k : ι) :
    (∫ x : ι → ℂ, (b j + c j * x j) * conj (b k + c k * x k) ∂(Measure.pi (fun j => (laws j).law))) =
      if j = k then ((‖b j‖ ^ 2 + ‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have h := centered_affine_gram_integral ((Measure.pi (fun j => (laws j).law))) (fun x => x j) (fun x => x k)
    (complex_row_coordinate_memLp laws j) (complex_row_coordinate_memLp laws k) (complex_row_coordinate_mean laws j) (complex_row_coordinate_mean laws k)
    (b j) (-c j) (b k) (-c k)
  simp only [neg_mul, sub_neg_eq_add] at h
  rw [h, complex_row_coordinate_gram]
  by_cases hjk : j = k
  · subst k
    simp only [ite_true, map_neg, mul_neg, neg_neg, mul_one, ← norm_sq_as_mul_conj, Complex.ofReal_add]
  · simp only [hjk, ite_false, mul_zero, neg_zero, add_zero]
    by_cases hji : j = diag
    · have hki : k ≠ diag := fun hk => hjk (hji.trans hk.symm)
      rw [hOff k hki, map_zero, mul_zero]
    · rw [hOff j hji, zero_mul]

end PeriodicBands
