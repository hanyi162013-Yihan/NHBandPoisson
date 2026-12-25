module

public import NHBandPoisson.CircularGaussianShiftLikelihood
public import NHBandPoisson.SchurFlagRegressionEnergy

/-! The Gaussian translation likelihood for a kernel vector only
depends on the projection of the Gaussian sample onto that kernel. -/

@[expose] public noncomputable section

open Matrix
open scoped NNReal ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

theorem prod_circularGaussianShiftLikelihood_eq_energy {J : Type*} [Fintype J]
    (σ : ℝ≥0) (y x : J→ℂ) :
    (∏ j, circularGaussianShiftLikelihood σ (y j) (x j)) =
      ENNReal.ofReal (Real.exp ((directionLengthSq x-directionLengthSq (x+y))/(2*(σ:ℝ)))) := by
  simp only [circularGaussianShiftLikelihood]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib]
  rfl

theorem prod_circularGaussianShiftLikelihood_eq_projected {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] (σ : ℝ≥0)
    (C : Matrix I J ℂ) (hC : (C*Cᴴ).det≠0)
    (y x : J→ℂ) (hy : C *ᵥ y=0) :
    let P := x-gaussianConstraintLift C (C *ᵥ x)
    (∏ j, circularGaussianShiftLikelihood σ (y j) (x j)) =
      ∏ j, circularGaussianShiftLikelihood σ (y j) (P j) := by
  intro P
  let L := gaussianConstraintLift C (C *ᵥ x)
  have hP : C *ᵥ P=0 := by
    change C *ᵥ (x-gaussianConstraintLift C (C *ᵥ x))=0
    rw [Matrix.mulVec_sub, gaussianConstraintLift_right_inverse C hC, sub_self]
  have hPy : C *ᵥ (P+y)=0 := by rw [Matrix.mulVec_add, hP, hy, zero_add]
  have hOrth (z : J→ℂ) (hz : C *ᵥ z=0) :
      directionLengthSq (L+z)=directionLengthSq L+directionLengthSq z := by
    have h := directionLengthSq_mulVec_add_of_orthogonal Cᴴ ((C*Cᴴ)⁻¹ *ᵥ (C *ᵥ x)) z
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h hz
  have hx : L+P=x := by dsimp only [L,P]; abel
  have hy' : L+(P+y)=x+y := by rw [← add_assoc, hx]
  have hxE := hOrth P hP
  have hyE := hOrth (P+y) hPy
  rw [hx] at hxE
  rw [hy'] at hyE
  rw [prod_circularGaussianShiftLikelihood_eq_energy, prod_circularGaussianShiftLikelihood_eq_energy,
    hxE, hyE, add_sub_add_left_eq_sub]

theorem gaussianConstraintRowDensity_mul_projectedShift {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] (σ : ℝ≥0)
    (C : Matrix I J ℂ) (hC : (C*Cᴴ).det≠0) (y x : J→ℂ) (hx : C *ᵥ x=0) :
    let Py := y-gaussianConstraintLift C (C *ᵥ y)
    gaussianConstraintRowDensity σ C (C *ᵥ y) *
      (∏ j, circularGaussianShiftLikelihood σ (Py j) (x j)) =
    gaussianConstraintRowDensity σ C 0 *
      ∏ j, circularGaussianShiftLikelihood σ (y j) (x j) := by
  intro Py
  let L := gaussianConstraintLift C (C *ᵥ y)
  have hPy : C *ᵥ Py=0 := by
    change C *ᵥ (y-gaussianConstraintLift C (C *ᵥ y))=0
    rw [Matrix.mulVec_sub, gaussianConstraintLift_right_inverse C hC, sub_self]
  have hy : L+(x+Py)=x+y := by dsimp only [L, Py]; abel
  have hxy : C *ᵥ (x+Py)=0 := by rw [Matrix.mulVec_add, hx, hPy, zero_add]
  have hE := directionLengthSq_mulVec_add_of_orthogonal Cᴴ
    ((C*Cᴴ)⁻¹ *ᵥ (C *ᵥ y)) (x+Py)
  rw [Matrix.conjTranspose_conjTranspose] at hE
  have hEnergy : directionLengthSq (x+y)=directionLengthSq L+directionLengthSq (x+Py) := by
    have h := hE hxy
    change directionLengthSq (L+(x+Py))=directionLengthSq L+directionLengthSq (x+Py) at h
    rwa [hy] at h
  have hDet : 0 ≤ (C*Cᴴ).det.re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose C).det_nonneg).1
  let c := ((2*Real.pi*(σ:ℝ))⁻¹ ^ Fintype.card I)/(C*Cᴴ).det.re
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : gaussianConstraintRowDensity σ C (C *ᵥ y) =
      ENNReal.ofReal (c*Real.exp (-directionLengthSq L/(2*(σ:ℝ)))) := by
    unfold gaussianConstraintRowDensity
    rw [← directionLengthSq_gaussianConstraintLift C hC]
    unfold c
    congr 1
    ring
  have h0 : gaussianConstraintRowDensity σ C 0=ENNReal.ofReal c := by
    unfold gaussianConstraintRowDensity c
    simp
  rw [hp, h0, prod_circularGaussianShiftLikelihood_eq_energy,
    prod_circularGaussianShiftLikelihood_eq_energy,
    ← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_nonneg _)), ← ENNReal.ofReal_mul hc,
    mul_assoc, ← Real.exp_add, hEnergy]
  rw [show -directionLengthSq L/(2*(σ:ℝ))+
    (directionLengthSq x-directionLengthSq (x+Py))/(2*(σ:ℝ)) =
    (directionLengthSq x-(directionLengthSq L+directionLengthSq (x+Py)))/(2*(σ:ℝ)) by ring]

end NHBandPoisson
