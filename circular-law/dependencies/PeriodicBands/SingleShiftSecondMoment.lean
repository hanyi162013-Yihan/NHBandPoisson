module

public import PeriodicBands.SingleShiftRowGram
public import EllipticLaw.Section4.IndependentFourthBound

/-! # The exact second moment equals the permanent for one arbitrary deterministic shift per row, under only centered unit second moments -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def singleShiftAffineFamily (b c : Matrix ι ι ℂ) : ι → ι → ℂ → ℂ := fun i j u => b i j + c i j * u
def singleShiftVariance (b c : Matrix ι ι ℂ) : Profile ι := fun i j => ‖b i j‖ ^ 2 + ‖c i j‖ ^ 2

theorem single_shift_permutation_gram_integrable (L : CenteredUnitLaw) (b c : Matrix ι ι ℂ)
    (σ τ : Equiv.Perm ι) :
    Integrable (fun x => entryPermutationProduct (singleShiftAffineFamily b c) σ x *
      conj (entryPermutationProduct (singleShiftAffineFamily b c) τ x)) (sampleMeasure L ι) := by
  exact tensor_gram_integrable (fun _ : ι => rowMeasure L ι)
    (fun i (x : ι → ℂ) => b i (σ i) + c i (σ i) * x (σ i))
    (fun i (x : ι → ℂ) => b i (τ i) + c i (τ i) * x (τ i))
    (fun i => complex_gram_integrable (single_shift_affine_row_memLp L (b i) (c i) (σ i))
      (single_shift_affine_row_memLp L (b i) (c i) (τ i)))

theorem single_shift_permutation_gram (L : CenteredUnitLaw) (d : ι → ι) (b c : Matrix ι ι ℂ)
    (hOff : ∀ i j, j ≠ d i → b i j = 0) (σ τ : Equiv.Perm ι) :
    (∫ x, entryPermutationProduct (singleShiftAffineFamily b c) σ x *
      conj (entryPermutationProduct (singleShiftAffineFamily b c) τ x) ∂sampleMeasure L ι) =
      if σ = τ then ∏ i, ((singleShiftVariance b c i (σ i) : ℝ) : ℂ) else 0 := by
  change (∫ x, (∏ i, (b i (σ i) + c i (σ i) * x i (σ i))) *
    conj (∏ i, (b i (τ i) + c i (τ i) * x i (τ i))) ∂Measure.pi (fun _ : ι => rowMeasure L ι)) = _
  rw [tensor_gram_integral (fun _ : ι => rowMeasure L ι)
    (fun i (x : ι → ℂ) => b i (σ i) + c i (σ i) * x (σ i))
    (fun i (x : ι → ℂ) => b i (τ i) + c i (τ i) * x (τ i))]
  have hRow (i : ι) := single_shift_affine_row_gram L (d i) (b i) (c i) (hOff i) (σ i) (τ i)
  simp_rw [hRow]
  by_cases hστ : σ = τ
  · subst τ
    simp only [ite_true]
    rfl
  · rw [if_neg hστ]
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra h
      push Not at h
      exact hστ (Equiv.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem single_shift_phase_second_moment (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (d : ι → ι) (b c : Matrix ι ι ℂ) (hOff : ∀ i j, j ≠ d i → b i j = 0) :
    Integrable (fun x => ‖independentPhaseValue w (singleShiftAffineFamily b c) x‖ ^ 2) (sampleMeasure L ι) ∧
    (∫ x, ‖independentPhaseValue w (singleShiftAffineFamily b c) x‖ ^ 2 ∂sampleMeasure L ι) =
      Matrix.permanent (singleShiftVariance b c) := by
  have hGram := single_shift_permutation_gram_integrable L b c
  have hi := finite_sum_norm_sq_integrable (sampleMeasure L ι) w.coeff
    (entryPermutationProduct (singleShiftAffineFamily b c)) hGram
  refine ⟨hi, ?_⟩
  apply Complex.ofReal_injective
  have h := finite_sum_second_moment (sampleMeasure L ι) w.coeff
    (entryPermutationProduct (singleShiftAffineFamily b c)) hGram
  simp_rw [single_shift_permutation_gram L d b c hOff] at h
  have hw (σ : Equiv.Perm ι) : w.coeff σ * conj (w.coeff σ) = 1 := by
    rw [← norm_sq_as_mul_conj, w.unit_modulus]
    norm_num
  have hInner (σ : Equiv.Perm ι) :
      (∑ τ, (w.coeff σ * conj (w.coeff τ)) *
        (if σ = τ then ∏ i, ((singleShiftVariance b c i (σ i) : ℝ) : ℂ) else 0)) =
      ∏ i, ((singleShiftVariance b c i (σ i) : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single σ]
    · simp [hw]
    · intro τ _ hτ
      simp [Ne.symm hτ]
    · simp
  simp_rw [hInner] at h
  change (((∫ x, ‖∑ σ, w.coeff σ * entryPermutationProduct (singleShiftAffineFamily b c) σ x‖ ^ 2 ∂sampleMeasure L ι) : ℝ) : ℂ) = _
  rw [h]
  have hPerm : (∑ σ : Equiv.Perm ι, ∏ i, singleShiftVariance b c i (σ i)) =
      Matrix.permanent (singleShiftVariance b c) := by
    simpa only [Matrix.permanent, Matrix.transpose_apply] using Matrix.permanent_transpose (singleShiftVariance b c)
  rw [← hPerm]
  push_cast
  rfl

end PeriodicBands
