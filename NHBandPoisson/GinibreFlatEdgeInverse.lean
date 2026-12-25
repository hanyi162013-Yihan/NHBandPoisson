module

public import NHBandPoisson.GinibreFlatEdgeSchur

/-! Fourier diagonalization bounds the flat edge inverse independently of the cycle length. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" n => Matrix (Fin n) (Fin n) ℂ

def ginibreFlatEdgeSchurValue (n : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  let f := cycleAveragingFourierValue n j
  (1+f)/3+(q/(1-q))*((1-f)/3)

theorem ginibreFlatEdgeSchurValue_lower (n : ℕ) {q : ℝ} (hq : 0≤q) (h₁ : q<1) (j : ℕ) :
    (2/9:ℝ)≤ginibreFlatEdgeSchurValue n q j := by
  obtain ⟨hL,hR⟩ := cycleAveragingFourierValue_mem n j
  have h : 0≤(q/(1-q))*((1-cycleAveragingFourierValue n j)/3) :=
    mul_nonneg (div_nonneg hq (sub_nonneg.mpr h₁.le)) (div_nonneg (sub_nonneg.mpr hR) (by norm_num))
  unfold ginibreFlatEdgeSchurValue
  linarith only [hL,h]

theorem ginibreFlatEdgeSchur_mul_fourier (l : ℕ) (q : ℝ) :
    ginibreFlatEdgeSchur (l+1) q*(ginibreUnitaryCycleFourier l).val =
      (ginibreUnitaryCycleFourier l).val*
        Matrix.diagonal (fun j : Fin (l+1) ↦ (ginibreFlatEdgeSchurValue (l+1) q j:ℂ)) := by
  let U := (ginibreUnitaryCycleFourier l).val
  let P := ginibreCycleAveragingComplex (l+1)
  let d (j : Fin (l+1)) := (cycleAveragingFourierValue (l+1) j:ℂ)
  have hU : U*Uᴴ=1 := Unitary.mul_star_self_of_mem (ginibreUnitaryCycleFourier l).property
  have hD : Uᴴ*P*U=Matrix.diagonal d := ginibreUnitaryCycleFourier_diagonalizes_average l
  have hP : P*U=U*Matrix.diagonal d := by
    rw [← hD,← Matrix.mul_assoc U (Uᴴ*P) U,← Matrix.mul_assoc U Uᴴ P,hU,Matrix.one_mul]
  change ginibreFlatEdgeSchur (l+1) q*U=_
  rw [ginibreFlatEdgeSchur,ginibreFlatEdgeTheta_gram,ginibreFlatEdgeKernel]
  change ((1/3:ℝ) • (1+P)+(q/(1-q)) • ((1/3:ℝ) • (1-P)))*U=_
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.add_mul,
    Matrix.sub_mul]
  simp only [Matrix.one_mul,hP]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_diagonal,
    ginibreFlatEdgeSchurValue,Complex.real_smul,d]
  push_cast
  ring

theorem ginibreFlatEdgeSchur_inverse_fourier (l : ℕ) {q : ℝ} (hq : 0≤q) (h₁ : q<1) :
    (ginibreFlatEdgeSchur (l+1) q)⁻¹ =
      (ginibreUnitaryCycleFourier l).val*
        Matrix.diagonal (fun j : Fin (l+1) ↦ (ginibreFlatEdgeSchurValue (l+1) q j:ℂ)⁻¹)*
        (ginibreUnitaryCycleFourier l).valᴴ := by
  let U := (ginibreUnitaryCycleFourier l).val
  let f (j : Fin (l+1)) := (ginibreFlatEdgeSchurValue (l+1) q j:ℂ)
  let D := Matrix.diagonal f
  let E := Matrix.diagonal (fun j ↦ (f j)⁻¹)
  have hU : U*Uᴴ=1 := Unitary.mul_star_self_of_mem (ginibreUnitaryCycleFourier l).property
  have hD : D*E=1 := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext j
    apply mul_inv_cancel₀
    exact Complex.ofReal_ne_zero.mpr ((by norm_num : (0:ℝ)<2/9).trans_le
      (ginibreFlatEdgeSchurValue_lower (l+1) hq h₁ j)).ne'
  have hDiag : ginibreFlatEdgeSchur (l+1) q*U=U*D := ginibreFlatEdgeSchur_mul_fourier l q
  apply Matrix.inv_eq_right_inv
  change ginibreFlatEdgeSchur (l+1) q*(U*E*Uᴴ)=1
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (ginibreFlatEdgeSchur (l+1) q) U E,
    hDiag,Matrix.mul_assoc U D E,hD,Matrix.mul_one,hU]

theorem l2_norm_inv_ginibreFlatEdgeSchur_le (l : ℕ) {q : ℝ} (hq : 0≤q) (h₁ : q<1) :
    ‖(ginibreFlatEdgeSchur (l+1) q)⁻¹‖≤9/2 := by
  let U := ginibreUnitaryCycleFourier l
  let f (j : Fin (l+1)) := (ginibreFlatEdgeSchurValue (l+1) q j:ℂ)⁻¹
  let D := Matrix.diagonal f
  have hU : ‖U.val‖=1 := CStarRing.norm_coe_unitary U
  have hUt : ‖U.valᴴ‖=1 := by rw [Matrix.l2_opNorm_conjTranspose,hU]
  have hD : ‖D‖≤9/2 := by
    unfold D
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_
    have hj := ginibreFlatEdgeSchurValue_lower (l+1) hq h₁ j
    have h0 : 0<ginibreFlatEdgeSchurValue (l+1) q j := (by norm_num : (0:ℝ)<2/9).trans_le hj
    dsimp only [f]
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg h0.le]
    exact ((inv_le_inv₀ h0 (by norm_num : (0:ℝ)<2/9)).mpr hj).trans_eq (by norm_num)
  rw [ginibreFlatEdgeSchur_inverse_fourier l hq h₁]
  change ‖U.val*D*U.valᴴ‖≤9/2
  calc
    _ ≤ ‖U.val*D‖*‖U.valᴴ‖ := norm_mul_le _ _
    _ ≤ (‖U.val‖*‖D‖)*‖U.valᴴ‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖D‖ := by rw [hU,hUt,one_mul,mul_one]
    _ ≤ _ := hD

end NHBandPoisson
