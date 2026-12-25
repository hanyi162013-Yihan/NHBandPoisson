module

public import PeriodicBands.GaussianCoefficientOperator
public import PeriodicBands.GaussianAffineRelativeSmallBall
public import EllipticLaw.Appendix.PolynomialBlockSystem

/-! # The actual constant-plus-coordinate Gaussian features form a proved polynomial block system -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gaussianAffineFeature : Option ι → EuclideanSpace ℝ ι → ℂ
  | none => fun _ => 1
  | some i => fun x => (x i : ℂ)

theorem gaussian_affine_feature_sum (c : Option ι → ℂ) (x : EuclideanSpace ℝ ι) :
    (∑ j, c j * gaussianAffineFeature j x) =
      c none + gaussianCoefficientOperator (fun i => c (some i)) x := by
  rw [gaussian_coefficient_operator_apply, Fintype.sum_option]
  simp only [gaussianAffineFeature, mul_one, Complex.real_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

theorem gaussian_affine_feature_scale (c : Option ι → ℂ) :
    gaussianAffineScale (gaussianCoefficientOperator (fun i => c (some i))) (c none) =
      weightedCoefficientScale (fun _ => 1) c := by
  unfold gaussianAffineScale weightedCoefficientScale
  rw [gaussian_coefficient_operator_energy, Fintype.sum_option]
  simp only [one_mul]

theorem gaussian_affine_feature_memLp (j : Option ι) :
    MemLp (gaussianAffineFeature j) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  cases j with
  | none => exact memLp_const _
  | some i =>
    have h : MemLp (fun x : EuclideanSpace ℝ ι => x i) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
      have hRaw := IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ ι))
        (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)) 2 (by norm_num)
      have hEq : (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i) : EuclideanSpace ℝ ι → ℝ) =
          (fun x => x i) := by
        funext x
        exact EuclideanSpace.basisFun_inner ι ℝ x i
      rw [hEq] at hRaw
      exact hRaw
    exact h.ofReal

theorem gaussian_affine_feature_smallBall (c : Option ι → ℂ)
    (hc : 0 < weightedCoefficientScale (fun _ => 1) c) :
    HasPowerSmallBall (stdGaussian (EuclideanSpace ℝ ι))
      (fun x => (∑ j, c j * gaussianAffineFeature j x) / (weightedCoefficientScale (fun _ => 1) c : ℂ))
      (16 + Real.exp 1) (1 / 2) := by
  let B := gaussianCoefficientOperator (fun i => c (some i))
  have hM : 0 < gaussianAffineScale B (c none) := by rwa [gaussian_affine_feature_scale]
  have hNon := (gaussian_affine_scale_positive_iff B (c none)).mp hM
  intro t ht ht1
  have hBall := gaussian_affine_relative_power_smallBall B (c none) hNon (Real.sqrt_pos.mpr ht)
  have hSub : {x : EuclideanSpace ℝ ι |
      ‖(∑ j, c j * gaussianAffineFeature j x) / (weightedCoefficientScale (fun _ => 1) c : ℂ)‖ ≤ t} ⊆
      {x | ‖c none + B x‖ ≤ gaussianAffineScale B (c none) * (Real.sqrt t) ^ 2} := by
    intro x hx
    change ‖(∑ j, c j * gaussianAffineFeature j x) / (weightedCoefficientScale (fun _ => 1) c : ℂ)‖ ≤ t at hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, gaussian_affine_feature_sum] at hx
    change ‖c none + B x‖ ≤ _
    rw [Real.sq_sqrt ht.le, gaussian_affine_feature_scale]
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hx
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
  have h := (measureReal_mono (h₂ := measure_ne_top _ _) hSub).trans hBall
  simpa only [Measure.real, Real.sqrt_eq_rpow] using h

def gaussianPolynomialBlockSystem : PolynomialBlockSystem (stdGaussian (EuclideanSpace ℝ ι))
    (gaussianAffineFeature (ι := ι)) where
  measurable := by intro j; cases j <;> unfold gaussianAffineFeature <;> fun_prop
  memLp := gaussian_affine_feature_memLp
  weight := fun _ => 1
  weight_pos := fun _ => zero_lt_one
  constant := 16 + Real.exp 1
  constant_pos := by positivity
  exponent := 1 / 2
  exponent_pos := by norm_num
  smallBall := gaussian_affine_feature_smallBall

end PeriodicBands
