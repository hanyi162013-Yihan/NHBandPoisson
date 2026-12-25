module

public import PeriodicBands.ComplexGaussianFrameLaw
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Actual Gaussian coisometric images have the standard lower-dimensional law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [CompleteSpace F]

theorem gaussian_coisometry_dual_norm (J : F →ₗᵢ[ℝ] E) (L : StrongDual ℝ F) :
    ‖L.comp J.toContinuousLinearMap.adjoint‖ = ‖L‖ := by
  calc
    _ = ‖(L.comp J.toContinuousLinearMap.adjoint).adjoint‖ := (ContinuousLinearMap.adjoint.norm_map _).symm
    _ = ‖J.toContinuousLinearMap.comp L.adjoint‖ := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    _ = ‖L.adjoint‖ := J.norm_toContinuousLinearMap_comp
    _ = ‖L‖ := ContinuousLinearMap.adjoint.norm_map L

theorem standard_gaussian_adjoint_isometry_map (J : F →ₗᵢ[ℝ] E) :
    Measure.map J.toContinuousLinearMap.adjoint (stdGaussian E) = stdGaussian F := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian]
  rw [gaussian_coisometry_dual_norm J L]

theorem standard_gaussian_adjoint_isometry_measurePreserving (J : F →ₗᵢ[ℝ] E) :
    MeasurePreserving J.toContinuousLinearMap.adjoint (stdGaussian E) (stdGaussian F) :=
  ⟨J.toContinuousLinearMap.adjoint.continuous.measurable, standard_gaussian_adjoint_isometry_map J⟩

theorem complex_euclidean_real_inner {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℝ x y = (inner ℂ x y).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact real_inner_eq_re_inner ℂ (x i) (y i)

def complexIsometryReal {d k : ℕ}
    (J : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
  { J.toLinearMap.restrictScalars ℝ with norm_map' := J.norm_map }

theorem complex_isometry_real_adjoint {d k : ℕ}
    (J : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    (complexIsometryReal J).toContinuousLinearMap.adjoint = J.toContinuousLinearMap.adjoint.restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ x (J y) = inner ℝ (J.toContinuousLinearMap.adjoint x) y
  calc
    _ = (inner ℂ x (J y)).re := complex_euclidean_real_inner x (J y)
    _ = (inner ℂ (J.toContinuousLinearMap.adjoint x) y).re :=
      congrArg Complex.re (J.toContinuousLinearMap.adjoint_inner_left y x).symm
    _ = _ := (complex_euclidean_real_inner (J.toContinuousLinearMap.adjoint x) y).symm

theorem standard_complex_gaussian_coisometry_measurePreserving {d k : ℕ}
    (J : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    MeasurePreserving J.toContinuousLinearMap.adjoint (standardComplexGaussian d) (standardComplexGaussian k) := by
  have h := standard_gaussian_adjoint_isometry_measurePreserving (complexIsometryReal J)
  rw [complex_isometry_real_adjoint] at h
  exact h

end PeriodicBands
