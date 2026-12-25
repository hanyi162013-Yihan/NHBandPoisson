module

public import NHBandPoisson.CircularGaussianRealCoordinates

/-! A finite family of complex projections of independent circular
Gaussians has a real multivariate Gaussian law with Gram covariance. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped ComplexConjugate Matrix NNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def complexProjectionFamily (a : I → J → ℂ) (z : J → ℂ) : I → ℂ :=
  fun i ↦ ∑ j, conj (a i j) * z j

def complexProjectionFamilyEuclidean (a : I → J → ℂ) (z : J → ℂ) :
    EuclideanSpace ℝ (I × Fin 2) :=
  WithLp.toLp 2 (fun p ↦ if p.2 = 0 then (complexProjectionFamily a z p.1).re else (complexProjectionFamily a z p.1).im)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem continuous_complexProjectionFamilyEuclidean (a : I → J → ℂ) :
    Continuous (complexProjectionFamilyEuclidean a) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I × Fin 2 ↦ ℝ)).comp
  apply continuous_pi
  intro p
  have h : Continuous (fun z : J → ℂ ↦ complexProjectionFamily a z p.1) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  by_cases hp : p.2 = 0
  · simpa only [hp, ite_true, Function.comp_def] using Complex.continuous_re.comp h
  · simpa only [hp, ite_false, Function.comp_def] using Complex.continuous_im.comp h

def complexProjectionRealMatrix (σ : ℝ≥0) (a : I → J → ℂ) : Matrix (I × Fin 2) (J × Fin 2) ℝ :=
  fun p q ↦ Real.sqrt σ *
    if p.2 = 0 then (if q.2 = 0 then (a p.1 q.1).re else (a p.1 q.1).im)
    else (if q.2 = 0 then -(a p.1 q.1).im else (a p.1 q.1).re)

set_option maxHeartbeats 1600000 in
theorem complexProjectionFamilyEuclidean_circularCoordinates (σ : ℝ≥0) (a : I → J → ℂ)
    (x : EuclideanSpace ℝ (J × Fin 2)) :
    complexProjectionFamilyEuclidean a (circularCoordinatesOfStandardGaussian σ x) =
      rectangularEuclideanLinear (complexProjectionRealMatrix σ a) x := by
  ext p
  rcases p with ⟨i, k⟩
  rw [rectangularEuclideanLinear_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases k
  · change (∑ j, conj (a i j) * circularCoordinatesOfStandardGaussian σ x j).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp [complexProjectionRealMatrix, circularCoordinatesOfStandardGaussian, realPairAsCircular, Complex.mul_re]
    ring
  · change (∑ j, conj (a i j) * circularCoordinatesOfStandardGaussian σ x j).im = _
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp [complexProjectionRealMatrix, circularCoordinatesOfStandardGaussian, realPairAsCircular, Complex.mul_im]
    ring

def complexProjectionRealCovariance (σ : ℝ≥0) (a : I → J → ℂ) : Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  complexProjectionRealMatrix σ a * (complexProjectionRealMatrix σ a)ᴴ

omit [DecidableEq I] [DecidableEq J] in
theorem posSemidef_complexProjectionRealCovariance (σ : ℝ≥0) (a : I → J → ℂ) :
    (complexProjectionRealCovariance σ a).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem map_circularGaussian_pi_complexProjectionFamilyEuclidean (σ : ℝ≥0) (a : I → J → ℂ) :
    (Measure.pi (fun _ : J ↦ circularGaussian σ)).map (complexProjectionFamilyEuclidean a) =
      multivariateGaussian (0 : EuclideanSpace ℝ (I × Fin 2)) (complexProjectionRealCovariance σ a) := by
  have h := measurePreserving_circularCoordinatesOfStandardGaussian (J := J) σ
  rw [← h.map_eq, Measure.map_map (continuous_complexProjectionFamilyEuclidean a).measurable h.measurable]
  rw [show complexProjectionFamilyEuclidean a ∘ circularCoordinatesOfStandardGaussian σ =
      rectangularEuclideanLinear (complexProjectionRealMatrix σ a) from
    funext (complexProjectionFamilyEuclidean_circularCoordinates σ a)]
  exact map_stdGaussian_rectangularEuclideanLinear _

end NHBandPoisson
