module

public import NHBandPoisson.CircularGaussianAffineLaplace
public import NHBandPoisson.PairedUnitaryCoordinateShareLimit

/-! The joint Laplace transform of the two squared Gaussian projections
is the reciprocal determinant of the corresponding two-dimensional tilt. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

theorem integral_circularGaussian_half_exp_neg_norm_sq {s : ℝ} (hs : 0 ≤ s) :
    (∫ z, Real.exp (-(s * ‖z‖ ^ 2)) ∂circularGaussian (1 / 2)) = (1 + s)⁻¹ := by
  simpa using integral_circularGaussian_half_exp_neg_affine_norm_sq 0 1 hs

def pairedGaussianLaplaceFactor (r s t : ℝ) : ℝ :=
  (1 + s + t + (1 - r) * s * t)⁻¹

def pairedShareLaplaceTest {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : BoundedContinuousFunction (ℝ × ℝ) ℝ where
  toFun p := Real.exp (-(s * max p.1 0 + t * max p.2 0))
  continuous_toFun := by fun_prop
  map_bounded' := ⟨1, by
    intro x y
    have hBound (p : ℝ × ℝ) :
        Real.exp (-(s * max p.1 0 + t * max p.2 0)) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      exact neg_nonpos.mpr (add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _)))
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ (hBound y).1 |>.trans (hBound x).2,
      sub_le_self _ (hBound x).1 |>.trans (hBound y).2⟩⟩

theorem pairedShareLaplaceTest_of_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {p : ℝ × ℝ}
    (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
    pairedShareLaplaceTest hs ht p = Real.exp (-(s * p.1 + t * p.2)) := by
  change Real.exp (-(s * max p.1 0 + t * max p.2 0)) = _
  rw [max_eq_left h₁, max_eq_left h₂]

theorem pairedShareLaplaceTest_mem_Icc {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (p : ℝ × ℝ) :
    pairedShareLaplaceTest hs ht p ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _))))⟩

set_option maxHeartbeats 2100000 in
theorem integral_circularGaussianPair_pairedShareLaplaceTest {r s t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ z, pairedShareLaplaceTest hs ht (gaussianPairSquaredOverlapProjection r z) ∂circularGaussianPair (1 / 2)) =
      pairedGaussianLaplaceFactor r s t := by
  let μ := circularGaussian (1 / 2)
  let a (x : ℂ) := ((Real.sqrt r : ℝ) : ℂ) * x
  let b := Real.sqrt (1 - r)
  let c := 1 + t * (1 - r)
  have hb : b ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr.2)
  have hc : 0 < c := by dsimp [c]; exact zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr hr.2)))
  have ha x : ‖a x‖ ^ 2 = r * ‖x‖ ^ 2 := by
    dsimp [a]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr.1]
  let F (z : ℂ × ℂ) := pairedShareLaplaceTest hs ht (gaussianPairSquaredOverlapProjection r z)
  have hF : Measurable F := (pairedShareLaplaceTest hs ht).continuous.measurable.comp
    (continuous_gaussianPairSquaredOverlapProjection r).measurable
  have hI : Integrable F (μ.prod μ) := Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by
      have h := pairedShareLaplaceTest_mem_Icc hs ht (gaussianPairSquaredOverlapProjection r z)
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)
  have hInner x : (∫ y, F (x, y) ∂μ) = c⁻¹ * Real.exp (-((s + t * r / c) * ‖x‖ ^ 2)) := by
    have hPoint y : F (x, y) =
        Real.exp (-(s * ‖x‖ ^ 2)) * Real.exp (-(t * ‖a x + (b : ℂ) * y‖ ^ 2)) := by
      change pairedShareLaplaceTest hs ht (‖x‖ ^ 2, ‖a x + (b : ℂ) * y‖ ^ 2) = _
      rw [pairedShareLaplaceTest_of_nonneg hs ht (sq_nonneg _) (sq_nonneg _), neg_add, Real.exp_add]
    simp_rw [hPoint, integral_const_mul]
    rw [integral_circularGaussian_half_exp_neg_affine_norm_sq (a x) b ht, hb, ha]
    change Real.exp (-(s * ‖x‖ ^ 2)) * (Real.exp (-(t * (r * ‖x‖ ^ 2) / c)) / c) = _
    rw [div_eq_mul_inv, ← mul_assoc, ← Real.exp_add, mul_comm]
    congr 2
    ring
  change (∫ z, F z ∂μ.prod μ) = _
  rw [integral_prod F hI]
  simp_rw [hInner, integral_const_mul]
  have hSlope : 0 ≤ s + t * r / c := add_nonneg hs (div_nonneg (mul_nonneg ht hr.1) hc.le)
  rw [integral_circularGaussian_half_exp_neg_norm_sq hSlope, pairedGaussianLaplaceFactor, ← mul_inv]
  congr 1
  have hC : c * (1 + (s + t * r / c)) = c + c * s + t * r := by field_simp [hc.ne']; ring
  rw [hC]
  unfold c
  ring

theorem integral_gaussianSquaredOverlapPairLaw_pairedShareLaplaceTest {r s t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ p, pairedShareLaplaceTest hs ht p ∂(gaussianSquaredOverlapPairLaw r : Measure (ℝ × ℝ))) =
      pairedGaussianLaplaceFactor r s t := by
  change (∫ p, pairedShareLaplaceTest hs ht p ∂(circularGaussianPair (1 / 2)).map
    (gaussianPairSquaredOverlapProjection r)) = _
  rw [integral_map (continuous_gaussianPairSquaredOverlapProjection r).measurable.aemeasurable
    (pairedShareLaplaceTest hs ht).continuous.aestronglyMeasurable]
  exact integral_circularGaussianPair_pairedShareLaplaceTest hr hs ht

end NHBandPoisson
