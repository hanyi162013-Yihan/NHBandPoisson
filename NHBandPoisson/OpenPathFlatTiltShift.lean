module

public import NHBandPoisson.OpenPathFlatBrownianLimit
public import NHBandPoisson.MultivariateGaussianLinearTilt
public import NHBandPoisson.QuadraticOpenBulkFiniteRatioDrift

/-! A terminal exponential tilt translates the exact open Gaussian by
its inverse precision response. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

def openPathFlatTiltShift (q W : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 ((W⁻¹ • (openPathFlatPrecision q n)⁻¹) *ᵥ (fun _ ↦ 1 / 2))

theorem openPathFlatTiltShift_apply (q W : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    openPathFlatTiltShift q W n i = (1 / (2 * W)) * (((openPathFlatPrecision q n)⁻¹ *ᵥ (fun _ ↦ 1)) i) := by
  change ((W⁻¹ • (openPathFlatPrecision q n)⁻¹) *ᵥ (fun _ ↦ 1 / 2)) i = _
  have he : (fun _ : Fin (n + 1) ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) • (fun _ ↦ 1) := by
    funext j
    simp [Pi.smul_apply]
  rw [he, Matrix.smul_mulVec, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem openPathFlatQuadraticTiltedLaw_eq_map_add {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    openPathFlatQuadraticTiltedLaw q W n =
      (openPathFlatQuadraticIncrementLaw q W n).map (fun x ↦ x + openPathFlatTiltShift q W n) := by
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := W⁻¹ • (openPathFlatPrecision q n)⁻¹
  have hK : K.PosDef := (posDef_openPathFlatPrecision hq hq' n).inv.smul (inv_pos.mpr hW)
  have he (x : EuclideanSpace ℝ (Fin (n + 1))) :
      quadraticOpenEndpointSum n x / 2 = (fun _ ↦ (1 / 2 : ℝ)) ⬝ᵥ x.ofLp := by
    rw [quadraticOpenEndpointSum_apply, dotProduct, ← Finset.mul_sum]
    ring
  unfold openPathFlatQuadraticTiltedLaw
  simp_rw [he]
  exact multivariateGaussian_zero_tilted_linear hK (fun _ ↦ 1 / 2)

private theorem sum_abs_vecMulVec_mulVec_one_le {I : Type*} [Fintype I] (v : I → ℝ) :
    (∑ i, |(Matrix.vecMulVec v v *ᵥ (fun _ ↦ 1)) i|) ≤ (∑ i, |v i|) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec]
  simp only [dotProduct, mul_one, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    abs_mul, ← Finset.sum_mul, pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

def openPathFlatDriftResponseBound (q : ℝ) : ℝ :=
  exactBoundaryInverseCoefficientBound q *
    ((openBulkInverseL1Bound q) ^ 2 + (openFirstBoundaryInverseL1Bound q) ^ 2)

theorem sum_abs_openPathFlatInverseResponse_sub_bulk_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    (∑ i, |(((openPathFlatPrecision q n)⁻¹ *ᵥ (fun _ ↦ 1)) i) - (2 * (1 - q) / 3)⁻¹|) ≤
      openPathFlatDriftResponseBound q := by
  let A := quadraticOpenBulkPrecision q n
  let B := openPathBoundaryInterpolatedPrecision q n 1 0
  let C := openPathFlatPrecision q n
  let one : Fin (n + 1) → ℝ := fun _ ↦ 1
  obtain ⟨u, v, s, t, hAB, hBC, hu, hv, hs, ht⟩ := exists_openFlatInverseBoundaryUpdates hq hq' n
  change B⁻¹ - A⁻¹ = _ at hAB
  change C⁻¹ - B⁻¹ = _ at hBC
  have hD : C⁻¹ - A⁻¹ = s • Matrix.vecMulVec u u + t • Matrix.vecMulVec v v := by
    rw [← hAB, ← hBC]
    abel
  have hE := congrArg (fun P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ P *ᵥ one) hD
  change (C⁻¹ - A⁻¹) *ᵥ one = _ at hE
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hE
  have hA : A⁻¹ *ᵥ one = fun _ ↦ (2 * (1 - q) / 3)⁻¹ :=
    quadraticOpenBulkPrecision_inv_mulVec_one hq hq' n
  let U := Matrix.vecMulVec u u *ᵥ one
  let V := Matrix.vecMulVec v v *ᵥ one
  have he (i : Fin (n + 1)) :
      ((C⁻¹ *ᵥ one) i) - (2 * (1 - q) / 3)⁻¹ = s * U i + t * V i := by
    rw [hA] at hE
    exact congrFun hE i
  have hU := sum_abs_vecMulVec_mulVec_one_le u
  have hV := sum_abs_vecMulVec_mulVec_one_le v
  have hK : 0 ≤ exactBoundaryInverseCoefficientBound q := (abs_nonneg s).trans hs
  change (∑ i, |(C⁻¹ *ᵥ one) i - (2 * (1 - q) / 3)⁻¹|) ≤ _
  simp_rw [he]
  calc
    _ ≤ ∑ i, (|s * U i| + |t * V i|) := Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
    _ = |s| * (∑ i, |U i|) + |t| * (∑ i, |V i|) := by
      simp_rw [abs_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ exactBoundaryInverseCoefficientBound q * (openBulkInverseL1Bound q) ^ 2 +
        exactBoundaryInverseCoefficientBound q * (openFirstBoundaryInverseL1Bound q) ^ 2 := by
      have h₁ := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i)) hu 2
      have h₂ := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)) hv 2
      exact add_le_add (mul_le_mul hs (hU.trans h₁) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hK)
        (mul_le_mul ht (hV.trans h₂) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hK)
    _ = _ := by unfold openPathFlatDriftResponseBound; ring

end NHBandPoisson
