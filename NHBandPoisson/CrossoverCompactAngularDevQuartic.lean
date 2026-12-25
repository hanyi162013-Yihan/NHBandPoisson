module

public import NHBandPoisson.CrossoverExpQuarticBound
public import NHBandPoisson.GinibreAngularExponentialDeviation

/-! The fourth homogeneous term in the compact site deviation and a
uniform fifth-order operator norm remainder. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactAngularDevQuartic (X Y : M) : M := (1/72:ℂ) • (X^4+Y^4)

private theorem realMatrix_smul_eq (s : ℝ) (X : M) : s • X=(s:ℂ) • X := by
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

set_option maxHeartbeats 3400000 in
private theorem compactAngExpQuartic_algebra (X Y : M) :
    let p (A : M) := 1+A+(1/2:ℝ) • A^2+(1/6:ℝ) • A^3+(1/24:ℝ) • A^4
    (1/3:ℂ) • ((p (Complex.I • X)-1)+(p ((-Complex.I) • Y)-1)) =
      ginibreAngularDevLinear X Y+ginibreAngularDevQuadratic X Y+ginibreAngularDevCubic X Y+
        crossoverCompactAngularDevQuartic X Y := by
  intro p
  have hI₂ : Complex.I^2= -1 := by rw [pow_two,Complex.I_mul_I]
  have hI₃ : Complex.I^3= -Complex.I := by rw [pow_succ,hI₂,neg_one_mul]
  have hI₄ : Complex.I^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hI₂,neg_sq,one_pow]
  have hN₂ : (-Complex.I)^2= -1 := by rw [neg_sq,hI₂]
  have hN₃ : (-Complex.I)^3=Complex.I := by rw [pow_succ,hN₂,neg_one_mul,neg_neg]
  have hN₄ : (-Complex.I)^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hN₂,neg_sq,one_pow]
  unfold p ginibreAngularDevLinear ginibreAngularDevQuadratic ginibreAngularDevCubic crossoverCompactAngularDevQuartic
  simp only [realMatrix_smul_eq,smul_pow,hI₂,hI₃,hI₄,hN₂,hN₃,hN₄,smul_add,smul_sub,smul_smul,one_smul]
  norm_num [Complex.ofReal_div]
  module

theorem norm_crossoverCompactAngularDevQuartic_le (X Y : M) {r : ℝ}
    (hX : ‖X‖≤r) (hY : ‖Y‖≤r) :
    ‖crossoverCompactAngularDevQuartic X Y‖≤r^4 := by
  have hC : ‖(1/72:ℂ)‖=1/72 := by
    rw [norm_div,norm_one,Complex.norm_ofNat]
  rw [crossoverCompactAngularDevQuartic,norm_smul,hC]
  have hx := (norm_pow_le' X (by decide : 0<(4:ℕ))).trans (pow_le_pow_left₀ (norm_nonneg _) hX 4)
  have hy := (norm_pow_le' Y (by decide : 0<(4:ℕ))).trans (pow_le_pow_left₀ (norm_nonneg _) hY 4)
  have h := (norm_add_le (X^4) (Y^4)).trans (add_le_add hx hy)
  linarith only [h,pow_nonneg ((norm_nonneg X).trans hX) 4]

theorem norm_crossoverCompactAngularDeviation_sub_quartic_le (hk : 0<k) (X Y : M)
    {r : ℝ} (hr : r≤1) (hX : ‖X‖≤r) (hY : ‖Y‖≤r) :
    ‖ginibreAngularExponentialDeviation X Y-
      (ginibreAngularDevLinear X Y+ginibreAngularDevQuadratic X Y+ginibreAngularDevCubic X Y+
        crossoverCompactAngularDevQuartic X Y)‖≤Real.exp 1*r^5 := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let p (A : M) := 1+A+(1/2:ℝ) • A^2+(1/6:ℝ) • A^3+(1/24:ℝ) • A^4
  let A := Complex.I • X
  let B := (-Complex.I) • Y
  have hA : ‖A‖≤r := by unfold A; rw [norm_smul,Complex.norm_I,one_mul]; exact hX
  have hB : ‖B‖≤r := by unfold B; rw [norm_smul,norm_neg,Complex.norm_I,one_mul]; exact hY
  have hA' : ‖ginibreMatrixExponential A-p A‖≤Real.exp 1*r^5 :=
    (norm_crossoverExp_sub_quartic_le A (hA.trans hr)).trans (by gcongr)
  have hB' : ‖ginibreMatrixExponential B-p B‖≤Real.exp 1*r^5 :=
    (norm_crossoverExp_sub_quartic_le B (hB.trans hr)).trans (by gcongr)
  rw [← compactAngExpQuartic_algebra X Y]
  change ‖(1/3:ℂ) • ((ginibreMatrixExponential A-1)+(ginibreMatrixExponential B-1))-
    (1/3:ℂ) • ((p A-1)+(p B-1))‖≤_
  rw [← smul_sub,show (ginibreMatrixExponential A-1)+(ginibreMatrixExponential B-1)-
    ((p A-1)+(p B-1))=(ginibreMatrixExponential A-p A)+(ginibreMatrixExponential B-p B) by abel,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have h := (norm_add_le _ _).trans (add_le_add hA' hB')
  nlinarith only [h,pow_nonneg ((norm_nonneg X).trans hX) 5,Real.exp_pos (1:ℝ)]

end NHBandPoisson
