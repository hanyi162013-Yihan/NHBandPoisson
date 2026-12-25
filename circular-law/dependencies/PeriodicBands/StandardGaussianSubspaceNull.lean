module

public import PeriodicBands.ComplexGaussianFrameLaw
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Actual standard Gaussian vectors charge no proper real or complex subspace -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem standard_gaussian_dual_law (L : StrongDual ℝ E) :
    Measure.map L (stdGaussian E) = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, L.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_stdGaussian, map_zero, variance_dual_stdGaussian]

theorem standard_gaussian_linear_kernel_null (L : StrongDual ℝ E) (hL : L ≠ 0) :
    (stdGaussian E) {x | L x = 0} = 0 := by
  have hVar : (‖L‖ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hL))).ne'
  have hNull : (Measure.map L (stdGaussian E)) {0} = 0 := by
    rw [standard_gaussian_dual_law]
    exact (gaussianReal_absolutelyContinuous 0 hVar) (by simp)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton (0 : ℝ))] at hNull
  exact hNull

theorem standard_gaussian_proper_real_subspace_null (V : Submodule ℝ E) (hV : V ≠ ⊤) :
    (stdGaussian E) (V : Set E) = 0 := by
  have hOrth : Vᗮ ≠ ⊥ := by
    intro h
    exact hV (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨u, huV, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hOrth
  let L : StrongDual ℝ E := innerSL ℝ u
  have hL : L ≠ 0 := by
    intro h
    have hNorm := congrArg norm h
    rw [norm_zero] at hNorm
    change ‖innerSL ℝ u‖ = 0 at hNorm
    rw [innerSL_apply_norm] at hNorm
    exact hu (norm_eq_zero.mp hNorm)
  apply measure_mono_null ?_ (standard_gaussian_linear_kernel_null L hL)
  intro x hx
  change inner ℝ u x = 0
  rw [real_inner_comm]
  exact V.inner_right_of_mem_orthogonal hx huV

theorem standard_complex_gaussian_proper_subspace_null {d : ℕ}
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (hV : V ≠ ⊤) :
    standardComplexGaussian d (V : Set (EuclideanSpace ℂ (Fin d))) = 0 := by
  have hReal : V.restrictScalars ℝ ≠ ⊤ := by
    intro h
    apply hV
    apply top_unique
    intro x hx
    have hMem : x ∈ V.restrictScalars ℝ := by rw [h]; trivial
    exact hMem
  exact standard_gaussian_proper_real_subspace_null (V.restrictScalars ℝ) hReal

end PeriodicBands
