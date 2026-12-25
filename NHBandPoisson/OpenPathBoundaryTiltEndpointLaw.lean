module

public import NHBandPoisson.OpenPathTwoFifthsBoundaryPairLimit
public import NHBandPoisson.OpenPathFlatEndpointSecondMoment

/-! The antisymmetric tilt shifts the boundary coordinates while the
Gaussian sum of all increments keeps its exact centered law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem sum_openPathFlatLinearTiltShift_boundaryDifference (n : ℕ) (a : ℝ) :
    (∑ i, openPathFlatLinearTiltShift (2 / 5) (a • openPathBoundaryDifference n) i) = 0 := by
  cases n with
  | zero => simp [openPathFlatLinearTiltShift, openPathBoundaryDifference]
  | succ k =>
    let H := openPathFlatPrecision (2 / 5) (k + 1)
    let u := H⁻¹ *ᵥ (Pi.single 0 (1 : ℝ))
    change (∑ i, (H⁻¹ *ᵥ (a • (Pi.single 0 1 - Pi.single (Fin.last (k + 1)) 1))) i) = 0
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, openPathFlatPrecision_inv_mulVec_single_last_twoFifths]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [show (∑ i : Fin (k + 2), u i.rev) = ∑ i, u i from Equiv.sum_comp Fin.revPerm u, sub_self, mul_zero]

theorem openPathFlatLinearTiltedIncrementLaw_map_sum_boundaryDifference (n : ℕ) (a : ℝ) :
    (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num)
      (a • openPathBoundaryDifference n) : Measure (Fin (n + 1) → ℝ)).map (fun x ↦ ∑ i, x i) =
      gaussianReal 0 (openPathFlatEndpointVariance (2 / 5) 1 n) := by
  let v := a • openPathBoundaryDifference n
  let u := openPathFlatLinearTiltShift (2 / 5) v
  let S (x : Fin (n + 1) → ℝ) := ∑ i, x i
  have hS : Measurable S := by unfold S; fun_prop
  have hT : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (x + u).ofLp) := by fun_prop
  rw [openPathFlatLinearTiltedIncrementLaw_eq_map_add, Measure.map_map hS hT]
  have hEq : S ∘ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (x + u).ofLp) =
      S ∘ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x.ofLp) := by
    funext x
    change (∑ i, (x + u) i) = ∑ i, x i
    rw [show (∑ i, (x + u) i) = ∑ i, (x i + u i) by simp only [PiLp.add_apply],
      Finset.sum_add_distrib, sum_openPathFlatLinearTiltShift_boundaryDifference n a, add_zero]
  rw [hEq, ← Measure.map_map hS (by fun_prop)]
  exact openPathFlatQuadraticIncrementLaw_map_ofLp_sum (by norm_num) (by norm_num) n

theorem openPathFlatGaussian_boundaryTilt_sum_test (n : ℕ) (a : ℝ)
    {F : ℝ → ℝ} (hF : Measurable F)
    (hI : Integrable (fun x : Fin (n + 1) → ℝ ↦ F (∑ i, x i))
      ((openPathFlatQuadraticIncrementLaw (2 / 5) 1 n).map (fun x ↦ x.ofLp))) :
    let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 n).map (fun x ↦ x.ofLp)
    let v := a • openPathBoundaryDifference n
    let S (x : Fin (n + 1) → ℝ) := ∑ i, x i
    Integrable (fun x ↦ Real.exp (v ⬝ᵥ x) * F (S x)) μ ∧
      (∫ x, Real.exp (v ⬝ᵥ x) * F (S x) ∂μ) =
        (∫ x, Real.exp (v ⬝ᵥ x) ∂μ) * ∫ x, F (S x) ∂μ := by
  intro μ v S
  let Q := openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) v
  let f (x : Fin (n + 1) → ℝ) := v ⬝ᵥ x
  have hS : Measurable S := by unfold S; fun_prop
  have hMap : (Q : Measure _).map S = μ.map S := by
    rw [openPathFlatLinearTiltedIncrementLaw_map_sum_boundaryDifference n a,
      openPathFlatQuadraticIncrementLaw_map_ofLp_sum (by norm_num) (by norm_num)]
  have hIQ : Integrable (fun x ↦ F (S x)) (Q : Measure _) := by
    apply (integrable_map_measure hF.aestronglyMeasurable hS.aemeasurable).mp
    rw [hMap]
    exact (integrable_map_measure hF.aestronglyMeasurable hS.aemeasurable).mpr hI
  have hEq : (∫ x, F (S x) ∂(Q : Measure _)) = ∫ x, F (S x) ∂μ := by
    rw [← integral_map hS.aemeasurable hF.aestronglyMeasurable, hMap,
      integral_map hS.aemeasurable hF.aestronglyMeasurable]
  have hQ : (Q : Measure _) = μ.tilted f :=
    openPathFlatLinearTiltedIncrementLaw_eq_tilted (by norm_num) (by norm_num) v
  have hExp : Integrable (fun x ↦ Real.exp (f x)) μ := by
    simpa only [one_mul] using (openPathFlatGaussian_linearExpMoment
      (q := 2 / 5) (by norm_num) (by norm_num) v 1).1
  rw [hQ] at hIQ hEq
  refine ⟨(integrable_tilted_iff hExp _).mp hIQ, ?_⟩
  rw [integral_tilted] at hEq
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div] at hEq
  have hZ : 0 < ∫ x, Real.exp (f x) ∂μ := by
    have h := (openPathFlatGaussian_linearExpMoment (q := 2 / 5) (by norm_num) (by norm_num) v 1).2
    simp only [one_mul] at h
    change (∫ x, Real.exp (v ⬝ᵥ x) ∂μ) = _ at h
    change 0 < ∫ x, Real.exp (v ⬝ᵥ x) ∂μ
    rw [h]
    exact Real.exp_pos _
  exact ((div_eq_iff hZ.ne').mp hEq).trans (mul_comm _ _)

end NHBandPoisson
