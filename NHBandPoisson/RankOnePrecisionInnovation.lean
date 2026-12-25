module

public import NHBandPoisson.QuadraticOpenBulkInverseBoundary

/-! A nonnegative rank-one precision update can be realized by a
rank-one contraction of the independent Gaussian input. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

def rankOnePrecisionInnovationCoefficient (b d : ℝ) : ℝ :=
  let s := Real.sqrt (1 + b * d)
  b / (s * (s + 1))

theorem rankOnePrecisionInnovationCoefficient_nonneg {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    0 ≤ rankOnePrecisionInnovationCoefficient b d := by
  unfold rankOnePrecisionInnovationCoefficient
  positivity

theorem rankOnePrecisionInnovationCoefficient_le {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    rankOnePrecisionInnovationCoefficient b d ≤ b := by
  let s := Real.sqrt (1 + b * d)
  have hs : 1 ≤ s := by
    unfold s
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hb hd) :
      (1 : ℝ) ≤ 1 + b * d)
  have h : 1 ≤ s * (s + 1) := one_le_mul_of_one_le_of_one_le hs (by linarith only [hs])
  exact div_le_self hb h

theorem two_mul_rankOnePrecisionInnovationCoefficient_sub_sq_mul {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    let a := rankOnePrecisionInnovationCoefficient b d
    2 * a - a ^ 2 * d = b / (1 + b * d) := by
  intro a
  let s := Real.sqrt (1 + b * d)
  have hp : 0 < 1 + b * d := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hS : s ^ 2 = 1 + b * d := Real.sq_sqrt hp.le
  have hT : 0 < s + 1 := by linarith only [hs]
  change 2 * (b / (s * (s + 1))) - (b / (s * (s + 1))) ^ 2 * d = b / (1 + b * d)
  rw [← hS]
  field_simp [hs.ne', hT.ne']
  linear_combination b * hS

theorem transpose_vecMulVec_self_real {I : Type*} (v : I → ℝ) :
    (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v := by
  ext i j
  exact mul_comm _ _

theorem rankOnePrecisionInnovation_covariance {I : Type*} [Fintype I] [DecidableEq I]
    {H A : Matrix I I ℝ} (hH : H.PosDef) (hCov : A * Aᵀ = H⁻¹)
    {b : ℝ} (hb : 0 ≤ b) (v : I → ℝ)
    (hH' : (H + b • Matrix.vecMulVec v v).PosDef) :
    let u := Aᵀ *ᵥ v
    let a := rankOnePrecisionInnovationCoefficient b (u ⬝ᵥ u)
    let B := 1 - a • Matrix.vecMulVec u u
    (A * B) * (A * B)ᵀ = (H + b • Matrix.vecMulVec v v)⁻¹ := by
  intro u a B
  let D := Matrix.vecMulVec u u
  let d := u ⬝ᵥ u
  let R := H + b • Matrix.vecMulVec v v
  let p := H⁻¹ *ᵥ v
  have hD : 0 ≤ d := by
    unfold d dotProduct
    exact Finset.sum_nonneg fun i _ ↦ by rw [← pow_two]; positivity
  have hBT : Bᵀ = B := by
    unfold B
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, transpose_vecMulVec_self_real]
  have hDD : D * D = d • D := by
    unfold D d
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have hCoeff : 2 * a - a ^ 2 * d = b / (1 + b * d) :=
    two_mul_rankOnePrecisionInnovationCoefficient_sub_sq_mul hb hD
  have hBB : B * B = 1 - (b / (1 + b * d)) • D := by
    rw [← hCoeff]
    change (1 - a • D) * (1 - a • D) = _
    rw [sub_mul, one_mul, mul_sub, smul_mul_assoc, mul_one, Matrix.mul_smul, Matrix.smul_mul, hDD]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hP : A *ᵥ u = p := by unfold u p; rw [Matrix.mulVec_mulVec, hCov]
  have hP' : u ᵥ* Aᵀ = p := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose, hP]
  have hDot : v ⬝ᵥ p = d := by
    rw [← hP, Matrix.dotProduct_mulVec]
    rw [← Matrix.mulVec_transpose]
  have hInv := inverse_rank_one_update (R := H) (O := R) hH hH' (-b) v (by
    unfold R
    rw [neg_smul, add_assoc, add_neg_cancel, add_zero])
  change R⁻¹ - H⁻¹ = (-b / (1 - -b * (v ⬝ᵥ p))) • Matrix.vecMulVec p p at hInv
  rw [hDot, neg_mul, sub_neg_eq_add, neg_div, neg_smul] at hInv
  have hInv' : R⁻¹ = H⁻¹ - (b / (1 + b * d)) • Matrix.vecMulVec p p := by
    exact (sub_eq_iff_eq_add.mp hInv).trans (by abel)
  have hAP : A * (D * Aᵀ) = Matrix.vecMulVec p p := by
    unfold D
    rw [Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, hP, hP']
  change _ = R⁻¹
  rw [Matrix.transpose_mul, hBT, Matrix.mul_assoc A B (B * Aᵀ),
    ← Matrix.mul_assoc B B Aᵀ, hBB, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.mul_smul, hCov, hAP, hInv']

end NHBandPoisson
