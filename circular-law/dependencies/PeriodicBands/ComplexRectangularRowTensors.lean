module

public import PeriodicBands.ComplexRowOrthonormalLabels
public import EllipticLaw.Appendix.TensorMoments

/-! # The actual constant-plus-label row tensors are orthonormal under arbitrary rectangular original law patterns -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
open EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

def complexRectangularRowTensor {m d : ℕ} (a : Fin m → Option (Fin d)) (x : Fin m → Fin d → ℂ) : ℂ :=
  ∏ i, complexRowLabel (a i) (x i)

theorem complex_rectangular_row_tensor_gram_integrable {m d : ℕ}
    (laws : Fin m → Fin d → CenteredUnitLaw) (a b : Fin m → Option (Fin d)) :
    Integrable (fun x => complexRectangularRowTensor a x * conj (complexRectangularRowTensor b x))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  exact EllipticLaw.tensor_gram_integrable _ _ _ (fun i => complexRowLabel_gram_integrable (laws i) (a i) (b i))

theorem complex_rectangular_row_tensor_gram {m d : ℕ}
    (laws : Fin m → Fin d → CenteredUnitLaw) (a b : Fin m → Option (Fin d)) :
    (∫ x, complexRectangularRowTensor a x * conj (complexRectangularRowTensor b x)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = if a = b then 1 else 0 := by
  unfold complexRectangularRowTensor
  rw [EllipticLaw.tensor_gram_integral]
  simp_rw [complexRowLabel_gram]
  by_cases hab : a = b
  · subst b
    simp
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h
      push Not at h
      exact hab (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end PeriodicBands
