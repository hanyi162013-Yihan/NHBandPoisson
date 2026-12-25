module

public import PeriodicBands.ComplexDeterminantRowChoiceExpansion
public import PeriodicBands.ComplexNoisePolynomialCutoff
public import PeriodicBands.OriginalDeterminantSecondMoment

/-! # Exact original-law determinant second moment for arbitrary deformation

The independent row-label tensors are orthonormal. Thus the second moment
is the squared coefficient energy of the exact determinant expansion and
is identical for every array of centered variance-one entry laws.
-/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def complexRowLabelTensor (a : ι → Option ι) (x : ι → ι → ℂ) : ℂ :=
  ∏ i, complexRowLabel (a i) (x i)

theorem complexRowLabelTensor_gram_integrable (laws : ι → ι → CenteredUnitLaw)
    (a b : ι → Option ι) :
    Integrable (fun x => complexRowLabelTensor a x * conj (complexRowLabelTensor b x))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  exact EllipticLaw.tensor_gram_integrable _ _ _ (fun i => complexRowLabel_gram_integrable (laws i) (a i) (b i))

theorem complexRowLabelTensor_gram (laws : ι → ι → CenteredUnitLaw) (a b : ι → Option ι) :
    (∫ x, complexRowLabelTensor a x * conj (complexRowLabelTensor b x)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      if a = b then 1 else 0 := by
  unfold complexRowLabelTensor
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

theorem complex_deformed_determinant_square_integrable (laws : ι → ι → CenteredUnitLaw)
    (K D : Matrix ι ι ℂ) :
    Integrable (fun x : ι → ι → ℂ => ‖Matrix.det (fun i j => K i j * x i j + D i j)‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  simp_rw [complex_determinant_row_choice_expansion]
  exact EllipticLaw.finite_sum_norm_sq_integrable _ (rowChoiceDeterminant K D) complexRowLabelTensor
    (complexRowLabelTensor_gram_integrable laws)

theorem complex_deformed_determinant_second_moment (laws : ι → ι → CenteredUnitLaw)
    (K D : Matrix ι ι ℂ) :
    (∫ x : ι → ι → ℂ, ‖Matrix.det (fun i j => K i j * x i j + D i j)‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      determinantRowChoiceEnergy K D := by
  classical
  apply Complex.ofReal_injective
  simp_rw [complex_determinant_row_choice_expansion]
  have h := EllipticLaw.finite_sum_second_moment
    (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))
    (rowChoiceDeterminant K D) complexRowLabelTensor (complexRowLabelTensor_gram_integrable laws)
  simp_rw [complexRowLabelTensor_gram laws] at h
  have hInner (a : ι → Option ι) :
      (∑ b : ι → Option ι, (rowChoiceDeterminant K D a * conj (rowChoiceDeterminant K D b)) *
        (if a = b then 1 else 0)) = ((‖rowChoiceDeterminant K D a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, mul_one, EllipticLaw.norm_sq_as_mul_conj]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [hInner] at h
  simpa only [complexRowLabelTensor, determinantRowChoiceEnergy, Complex.ofReal_sum] using h

theorem complex_deformed_determinant_second_moment_law_invariant
    (laws laws' : ι → ι → CenteredUnitLaw) (K D : Matrix ι ι ℂ) :
    (∫ x : ι → ι → ℂ, ‖Matrix.det (fun i j => K i j * x i j + D i j)‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
    (∫ x : ι → ι → ℂ, ‖Matrix.det (fun i j => K i j * x i j + D i j)‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws' i j).law))) := by
  rw [complex_deformed_determinant_second_moment, complex_deformed_determinant_second_moment]

theorem complex_noise_determinant_second_moment {w : ℕ}
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    (∫ x, ‖(complexRectangularNoise θ x + D).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      determinantRowChoiceEnergy (fun i j => θ i j / (Real.sqrt w : ℂ)) D := by
  have h := complex_deformed_determinant_second_moment laws
    (fun i j => θ i j / (Real.sqrt w : ℂ)) D
  have hMatrix (x : Fin w → Fin w → ℂ) : complexRectangularNoise θ x + D =
      (fun i j => θ i j / (Real.sqrt w : ℂ) * x i j + D i j) := by
    ext i j
    simp only [complexRectangularNoise, Matrix.add_apply, div_mul_eq_mul_div]
  simp_rw [hMatrix]
  exact h

end PeriodicBands
