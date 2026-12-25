module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Coordinate moments of a centered finite-dimensional Gaussian law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem memLp_multivariateGaussian_coordinate (K : Matrix I I ℝ) (i : I) :
    MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2 (multivariateGaussian 0 K) := by
  let e : EuclideanSpace ℝ I →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I ↦ ℝ) i
  change MemLp (e ∘ id) 2 (multivariateGaussian 0 K)
  exact e.comp_memLp' IsGaussian.memLp_two_id

theorem integral_multivariateGaussian_coordinate (K : Matrix I I ℝ) (i : I) :
    (∫ x : EuclideanSpace ℝ I, x i ∂multivariateGaussian 0 K) = 0 := by
  let e : EuclideanSpace ℝ I →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I ↦ ℝ) i
  change (∫ x : EuclideanSpace ℝ I, e x ∂multivariateGaussian 0 K) = 0
  rw [e.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]

theorem integral_multivariateGaussian_coordinate_sq {K : Matrix I I ℝ} (hK : K.PosSemidef) (i : I) :
    (∫ x : EuclideanSpace ℝ I, (x i) ^ 2 ∂multivariateGaussian 0 K) = K i i := by
  have h := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I)) hK i
  rw [variance_eq_sub (memLp_multivariateGaussian_coordinate K i)] at h
  change (∫ x : EuclideanSpace ℝ I, (x i) ^ 2 ∂multivariateGaussian 0 K) -
    (∫ x : EuclideanSpace ℝ I, x i ∂multivariateGaussian 0 K) ^ 2 = _ at h
  simpa only [integral_multivariateGaussian_coordinate, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using h

end NHBandPoisson
