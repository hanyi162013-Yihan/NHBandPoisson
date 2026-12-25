module

public import NHBandPoisson.GinibreAffineMatrixControl
public import NHBandPoisson.GinibreBorderPerturbationNorms
public import NHBandPoisson.GinibreMatrixLogChart
public import NHBandPoisson.GinibreRingLocalAugmented

/-! The first-order angular terms are conjugated logarithmic increments.
Their traces are independent of the conjugating site height. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "next" => finRotate (l+1)

theorem norm_ginibreL2Operator_le_card_mul_operator (A : M) :
    ‖A‖≤(k:ℝ)*ginibreMatrixOperatorNorm A := by
  have hOp : 0≤ginibreMatrixOperatorNorm A := by
    rw [ginibreMatrixOperatorNorm_eq]
    positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (sq_norm_ginibreL2Operator_le_frobenius A).trans ?_
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ _ : Fin k, ∑ _ : Fin k, ginibreMatrixOperatorNorm A^2 :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_ginibreMatrixOperatorNorm A i j) 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

open scoped Matrix.Norms.Operator in
private theorem ginibreMatrixExponential_firstOrder_operator (hk : 0<k) (A : M) (hA : ‖A‖≤1) :
    ‖ginibreMatrixExponential A-1-A‖≤(Real.exp 1+1)*‖A‖^2 := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let B := (1/2:ℝ) • A^2+(1/6:ℝ) • A^3
  have hAlg : ginibreMatrixExponential A-1-A=(ginibreMatrixExponential A-(1+A+B))+B := by abel
  rw [hAlg]
  have h₂ : ‖A‖^4≤‖A‖^2 := by
    rw [show (4:ℕ)=2+2 by decide,pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hA)
  have h₃ : ‖A‖^3≤‖A‖^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hA
  have hCubic : ‖ginibreMatrixExponential A-(1+A+B)‖≤Real.exp 1*‖A‖^4 := by
    simpa only [B,← add_assoc,ginibreMatrixOperatorNorm] using ginibreMatrixExponential_cubic_bound hk A hA
  have hB : ‖B‖≤‖A‖^2 := by
    unfold B
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ)),
      Real.norm_of_nonneg (by norm_num : 0≤(1/6:ℝ))]
    have he₂ := norm_pow_le A 2
    have he₃ := (norm_pow_le A 3).trans h₃
    linarith only [he₂,he₃,sq_nonneg ‖A‖]
  exact (norm_add_le _ _).trans ((add_le_add
    (hCubic.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _))) hB).trans_eq (by ring))

theorem ginibreMatrixExponential_affine (hk : 0<k) (A : M) {r : ℝ} (hr : 0≤r) (h₁ : r≤1)
    (hA : ginibreMatrixOperatorNorm A≤r) :
    GinibreAffineMatrixControl r ((k:ℝ)*(Real.exp 1+1)) (ginibreMatrixExponential A) 1 A := by
  have hOp : 0≤ginibreMatrixOperatorNorm A := by
    rw [ginibreMatrixOperatorNorm_eq]
    positivity
  refine ⟨by positivity,?_,?_⟩
  · refine (norm_ginibreL2Operator_le_card_mul_operator A).trans ?_
    have hK := mul_nonneg (Real.exp_nonneg 1) (mul_nonneg (Nat.cast_nonneg k) hr)
    nlinarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg k : 0≤(k:ℝ)),hK]
  · refine (norm_ginibreL2Operator_le_card_mul_operator _).trans ?_
    have h := ginibreMatrixExponential_firstOrder_operator hk A (hA.trans h₁)
    have hp := pow_le_pow_left₀ hOp hA 2
    calc
      _ ≤ (k:ℝ)*((Real.exp 1+1)*ginibreMatrixOperatorNorm A^2) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)
      _ ≤ (k:ℝ)*((Real.exp 1+1)*r^2) := by gcongr
      _ = _ := by ring

theorem ginibreAffineMatrixControl_unitary_conj {r C : ℝ} {A P : M} (u : U)
    (h : GinibreAffineMatrixControl r C A 1 P) :
    GinibreAffineMatrixControl r C (u.val*A*u.valᴴ) 1 (u.val*P*u.valᴴ) := by
  have hNorm (X : M) : ‖u.val*X*u.valᴴ‖=‖X‖ := by
    change ‖u.val*X*(u⁻¹).val‖=‖X‖
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  have hOne : u.val*(1:M)*u.valᴴ=1 := by
    rw [Matrix.mul_one]
    exact Unitary.mul_star_self_of_mem u.property
  refine ⟨h.constant_nonneg,by simpa only [hNorm] using h.norm_linear_le,?_⟩
  calc
    _ = ‖u.val*(A-1-P)*u.valᴴ‖ := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,hOne]
    _ = ‖A-1-P‖ := hNorm _
    _ ≤ _ := h.norm_remainder_le

open scoped Matrix.Norms.Operator in
private theorem ginibreMatrixOperatorNorm_smul_linear (t : ℂ) (A : M) :
    ginibreMatrixOperatorNorm (t • A)=‖t‖*ginibreMatrixOperatorNorm A := norm_smul t A

theorem ginibreRingRelativeUnitary_adjacent_affine (hk : 0<k) (u : J → U) (Ξ : J → M)
    (hΞ : ∀ i, (Ξ i).IsHermitian)
    (hu : ∀ i, u (next i)=u i*ginibreHermitianExponential (Ξ i) (hΞ i))
    (i : J) {r : ℝ} (hr : 0≤r) (h₁ : r≤1)
    (hSize : ginibreMatrixOperatorNorm (Ξ i)≤r) :
    let C := (k:ℝ)*(Real.exp 1+1)
    let P := (u i).val*(Complex.I • Ξ i)*(u i).valᴴ
    GinibreAffineMatrixControl r C (ginibreRingRelativeUnitary u (next i) i) 1 P ∧
    GinibreAffineMatrixControl r C (ginibreRingRelativeUnitary u i (next i)) 1 (-P) ∧
    P.trace=Complex.I*(Ξ i).trace := by
  intro C P
  have hNorm (t : ℂ) (ht : ‖t‖=1) : ginibreMatrixOperatorNorm (t • Ξ i)≤r := by
    rw [ginibreMatrixOperatorNorm_smul_linear,ht,one_mul]
    exact hSize
  have hE := ginibreMatrixExponential_affine hk (Complex.I • Ξ i) hr h₁ (hNorm _ Complex.norm_I)
  have hForward : GinibreAffineMatrixControl r C (ginibreRingRelativeUnitary u (next i) i) 1 P := by
    rw [ginibreRingRelativeUnitary,hu]
    exact ginibreAffineMatrixControl_unitary_conj (u i) hE
  refine ⟨hForward,?_,?_⟩
  · have hRev : (ginibreRingRelativeUnitary u (next i) i)ᴴ=ginibreRingRelativeUnitary u i (next i) := by
      simp [ginibreRingRelativeUnitary,Matrix.conjTranspose_mul]
    have hPS : Pᴴ=-P := by
      unfold P
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul,(hΞ i).eq,Complex.star_def,Complex.conj_I,neg_smul,
        Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
    simpa only [hRev,Matrix.conjTranspose_one,hPS] using hForward.conjTranspose
  · unfold P
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul,
      Matrix.trace_smul,smul_eq_mul]

end NHBandPoisson
