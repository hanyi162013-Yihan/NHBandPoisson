module

public import PeriodicBands.GaussianOperatorEnergyMoment

/-! # The affine Gaussian normalization is the actual root second moment and is positive exactly for a nonzero affine map -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gaussianAffineScale (B : EuclideanSpace ℝ ι →L[ℝ] E) (u : E) : ℝ :=
  Real.sqrt (‖u‖ ^ 2 + gaussianOperatorEnergy B)

theorem gaussian_operator_energy_zero_iff (B : EuclideanSpace ℝ ι →L[ℝ] E) :
    gaussianOperatorEnergy B = 0 ↔ B = 0 := by
  constructor
  · intro h
    have hBasis (i : ι) : B (EuclideanSpace.basisFun ι ℝ i) = 0 := by
      have hTerm := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖B (EuclideanSpace.basisFun ι ℝ j)‖)
        (Finset.mem_univ i)
      change ‖B (EuclideanSpace.basisFun ι ℝ i)‖ ^ 2 ≤ gaussianOperatorEnergy B at hTerm
      rw [h] at hTerm
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (B (EuclideanSpace.basisFun ι ℝ i))])
    apply ContinuousLinearMap.ext
    intro x
    change B x = 0
    rw [real_operator_coordinate_expansion]
    simp only [hBasis, smul_zero, Finset.sum_const_zero]
  · rintro rfl
    simp [gaussianOperatorEnergy]

theorem gaussian_affine_scale_square (B : EuclideanSpace ℝ ι →L[ℝ] E) (u : E) :
    gaussianAffineScale B u ^ 2 = ‖u‖ ^ 2 + gaussianOperatorEnergy B :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (gaussian_operator_energy_nonneg B))

theorem gaussian_affine_scale_positive_iff (B : EuclideanSpace ℝ ι →L[ℝ] E) (u : E) :
    0 < gaussianAffineScale B u ↔ u ≠ 0 ∨ B ≠ 0 := by
  rw [gaussianAffineScale, Real.sqrt_pos]
  have hE := gaussian_operator_energy_nonneg B
  constructor
  · intro h
    by_contra h'
    simp only [not_or, not_not] at h'
    rcases h' with ⟨rfl, rfl⟩
    simp [gaussianOperatorEnergy] at h
  · rintro (hu | hB)
    · have hU := sq_pos_of_pos (norm_pos_iff.mpr hu)
      linarith
    · have hS : gaussianOperatorEnergy B ≠ 0 := by
        intro h
        exact hB ((gaussian_operator_energy_zero_iff B).mp h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (lt_of_le_of_ne hE (Ne.symm hS))

theorem gaussian_affine_scale_actual_second_moment (B : EuclideanSpace ℝ ι →L[ℝ] E) (u : E) :
    (∫ x, ‖u + B x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) = gaussianAffineScale B u ^ 2 := by
  rw [(gaussian_affine_operator_energy_moment B u).2, gaussian_affine_scale_square]

end PeriodicBands
