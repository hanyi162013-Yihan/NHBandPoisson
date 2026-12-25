module

public import NHBandPoisson.GinibreMatrixExponentialTaylor
public import NHBandPoisson.GinibreAngularTaylorCoefficients

/-! Relate the exact angular exponential deviation to its first three homogeneous terms. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreAngularExponentialDeviation (X Y : M) : M :=
  (1/3:ℂ) • ((ginibreMatrixExponential (Complex.I • X)-1) +
    (ginibreMatrixExponential ((-Complex.I) • Y)-1))

private theorem ginibreRealMatrix_smul_eq (s : ℝ) (X : M) : s • X = (s:ℂ) • X := by
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

private theorem ginibreAngExpCubic_algebra (X Y : M) :
    let p (A : M) := 1+A+(1/2:ℝ) • A^2+(1/6:ℝ) • A^3
    (1/3:ℂ) • ((p (Complex.I • X)-1)+(p ((-Complex.I) • Y)-1)) =
      ginibreAngularDevLinear X Y+ginibreAngularDevQuadratic X Y+ginibreAngularDevCubic X Y := by
  intro p
  have hI₂ : Complex.I^2 = -1 := by rw [pow_two,Complex.I_mul_I]
  have hI₃ : Complex.I^3 = -Complex.I := by rw [pow_succ,hI₂,neg_one_mul]
  have hN₂ : (-Complex.I)^2 = -1 := by rw [neg_sq,hI₂]
  have hN₃ : (-Complex.I)^3 = Complex.I := by rw [pow_succ,hN₂,neg_one_mul,neg_neg]
  unfold p ginibreAngularDevLinear ginibreAngularDevQuadratic ginibreAngularDevCubic
  simp only [ginibreRealMatrix_smul_eq,smul_pow,hI₂,hI₃,hN₂,hN₃,smul_add,smul_sub,smul_smul]
  norm_num [Complex.ofReal_div]
  module

theorem norm_ginibreAngularExponentialDeviation_sub_cubic_le (hk : 0 < k) (X Y : M)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : ginibreMatrixOperatorNorm X ≤ r)
    (hy : ginibreMatrixOperatorNorm Y ≤ r) :
    ginibreMatrixOperatorNorm (ginibreAngularExponentialDeviation X Y -
      (ginibreAngularDevLinear X Y+ginibreAngularDevQuadratic X Y+ginibreAngularDevCubic X Y)) ≤
      Real.exp 1*r^4 := by
  let p (A : M) := 1+A+(1/2:ℝ) • A^2+(1/6:ℝ) • A^3
  let A := Complex.I • X
  let B := (-Complex.I) • Y
  have hA : ‖A‖ ≤ r := by unfold A; rw [norm_smul,Complex.norm_I,one_mul]; exact hx
  have hB : ‖B‖ ≤ r := by unfold B; rw [norm_smul,norm_neg,Complex.norm_I,one_mul]; exact hy
  have hX := ginibreMatrixExponential_cubic_bound hk A (hA.trans hr')
  have hY := ginibreMatrixExponential_cubic_bound hk B (hB.trans hr')
  rw [← ginibreAngExpCubic_algebra X Y]
  change ‖(1/3:ℂ) • ((ginibreMatrixExponential A-1)+(ginibreMatrixExponential B-1))-
      (1/3:ℂ) • ((p A-1)+(p B-1))‖ ≤ _
  rw [← smul_sub,show (ginibreMatrixExponential A-1)+(ginibreMatrixExponential B-1)-
    ((p A-1)+(p B-1)) = (ginibreMatrixExponential A-p A)+(ginibreMatrixExponential B-p B) by abel,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  change ‖ginibreMatrixExponential A-p A‖ ≤ Real.exp 1*‖A‖^4 at hX
  change ‖ginibreMatrixExponential B-p B‖ ≤ Real.exp 1*‖B‖^4 at hY
  have h : ‖(ginibreMatrixExponential A-p A)+(ginibreMatrixExponential B-p B)‖ ≤
      Real.exp 1*r^4+Real.exp 1*r^4 :=
    (norm_add_le _ _).trans (add_le_add (hX.trans (by gcongr)) (hY.trans (by gcongr)))
  linarith only [h,show 0 ≤ Real.exp 1*r^4 by positivity]

theorem norm_ginibreAngularDeviation_coefficients_le (hk : 0 < k) (X Y : M)
    {r : ℝ} (hr : 0 ≤ r) (hx : ginibreMatrixOperatorNorm X ≤ r)
    (hy : ginibreMatrixOperatorNorm Y ≤ r) :
    ginibreMatrixOperatorNorm (ginibreAngularDevLinear X Y) ≤ r ∧
    ginibreMatrixOperatorNorm (ginibreAngularDevQuadratic X Y) ≤ r^2 ∧
    ginibreMatrixOperatorNorm (ginibreAngularDevCubic X Y) ≤ r^3 := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  constructor
  · unfold ginibreMatrixOperatorNorm ginibreAngularDevLinear
    rw [norm_smul,norm_div,Complex.norm_I,Complex.norm_ofNat]
    have h := (norm_sub_le X Y).trans (add_le_add hx hy)
    linarith only [h,hr]
  constructor
  · unfold ginibreMatrixOperatorNorm ginibreAngularDevQuadratic
    rw [norm_smul,norm_neg,norm_div,norm_one,Complex.norm_ofNat]
    have h := (norm_add_le (X^2) (Y^2)).trans (add_le_add
      ((norm_pow_le X 2).trans (pow_le_pow_left₀ (norm_nonneg _) hx _))
      ((norm_pow_le Y 2).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)))
    linarith only [h,sq_nonneg r]
  · unfold ginibreMatrixOperatorNorm ginibreAngularDevCubic
    rw [norm_smul,norm_neg,norm_div,Complex.norm_I,Complex.norm_ofNat]
    have h := (norm_sub_le (X^3) (Y^3)).trans (add_le_add
      ((norm_pow_le X 3).trans (pow_le_pow_left₀ (norm_nonneg _) hx _))
      ((norm_pow_le Y 3).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)))
    linarith only [h,show 0 ≤ r^3 by positivity]

end NHBandPoisson
