module

public import NHBandPoisson.GinibreDeterminantUniformDifference
public import NHBandPoisson.GinibreBandedInverse

/-! Fixed-rank Jacobi determinants are stable under a perturbation of
the ambient operator and the normal frame, uniformly in ambient size. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
local notation "A" => Matrix I I ℂ
local notation "W" => Matrix I F ℂ
local notation "B" => Matrix F F ℂ

theorem norm_ginibreMatrixInverse_sub_inverse_le (T T₀ : A) (hT : IsUnit T.det) (hT₀ : IsUnit T₀.det)
    {K : ℝ} (hK : 0≤K) (hInv : ‖T⁻¹‖≤K) (hInv₀ : ‖T₀⁻¹‖≤K) :
    ‖T⁻¹-T₀⁻¹‖≤K^2*‖T-T₀‖ := by
  rw [Matrix.inv_sub_inv (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).mpr hT)
    ((Matrix.isUnit_iff_isUnit_det _).mpr hT₀))]
  calc
    _ ≤ (‖T⁻¹‖*‖T₀-T‖)*‖T₀⁻¹‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (K*‖T₀-T‖)*K := by gcongr
    _ = _ := by rw [norm_sub_rev T₀ T]; ring

theorem norm_ginibreJacobiMatrix_sub_le_of_norm_le (T T₀ : A) (C C₀ : W)
    (hT : IsUnit T.det) (hT₀ : IsUnit T₀.det) {K L : ℝ} (hK : 0≤K)
    (hInv : ‖T⁻¹‖≤K) (hInv₀ : ‖T₀⁻¹‖≤K) (hC : ‖C‖≤L) (hC₀ : ‖C₀‖≤L) :
    ‖Cᴴ*T⁻¹*C-C₀ᴴ*T₀⁻¹*C₀‖≤L^2*K^2*‖T-T₀‖+2*L*K*‖C-C₀‖ := by
  have hQ := norm_ginibreMatrixInverse_sub_inverse_le T T₀ hT hT₀ hK hInv hInv₀
  have hL : 0≤L := (norm_nonneg _).trans hC

  have hThree (U : Matrix F I ℂ) (S : A) (V : W) :
      ‖U*S*V‖≤‖U‖*‖S‖*‖V‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have he : Cᴴ*T⁻¹*C-C₀ᴴ*T₀⁻¹*C₀=
      Cᴴ*(T⁻¹-T₀⁻¹)*C+(Cᴴ-C₀ᴴ)*T₀⁻¹*C+C₀ᴴ*T₀⁻¹*(C-C₀) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he]
  calc
    _ ≤ ‖Cᴴ*(T⁻¹-T₀⁻¹)*C‖+‖(Cᴴ-C₀ᴴ)*T₀⁻¹*C‖+‖C₀ᴴ*T₀⁻¹*(C-C₀)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ L*(K^2*‖T-T₀‖)*L+‖C-C₀‖*K*L+L*K*‖C-C₀‖ := by
      refine add_le_add (add_le_add ((hThree _ _ _).trans ?_) ((hThree _ _ _).trans ?_))
        ((hThree _ _ _).trans ?_)
      · rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
      · rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
        gcongr
      · rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
    _ = _ := by ring

theorem norm_det_ginibreJacobiMatrix_sub_le_of_norm_le (T T₀ : A) (C C₀ : W)
    (hT : IsUnit T.det) (hT₀ : IsUnit T₀.det) {K L : ℝ} (hK : 1≤K) (hL : 1≤L)
    (hInv : ‖T⁻¹‖≤K) (hInv₀ : ‖T₀⁻¹‖≤K) (hC : ‖C‖≤L) (hC₀ : ‖C₀‖≤L) :
    ‖(Cᴴ*T⁻¹*C).det-(C₀ᴴ*T₀⁻¹*C₀).det‖≤
      ((Fintype.card F).factorial:ℝ)*(Fintype.card F:ℝ)*
        (L^2*K^2*‖T-T₀‖+2*L*K*‖C-C₀‖)*(K*L^2)^(Fintype.card F) := by
  have hK₀ := zero_le_one.trans hK
  have hNorm (S : A) (V : W) (hS : ‖S‖≤K) (hV : ‖V‖≤L) :
      ‖Vᴴ*S*V‖≤K*L^2 := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply ((mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg V))).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    calc
      _ ≤ (L*K)*L := by gcongr
      _ = _ := by ring
  let B₁ : B := Cᴴ*T⁻¹*C
  let B₀ : B := C₀ᴴ*T₀⁻¹*C₀
  have hL₀ := zero_le_one.trans hL
  have hKL : 1≤K*L^2 := by
    have hL₂ := pow_le_pow_left₀ zero_le_one hL 2
    exact (by simpa only [one_pow,one_mul] using mul_le_mul hK hL₂ (by norm_num : 0≤(1:ℝ)^2) hK₀)
  let e := L^2*K^2*‖T-T₀‖+2*L*K*‖C-C₀‖
  exact norm_det_sub_det_le_of_entries B₁ B₀ (K*L^2) e hKL (by unfold e; positivity)
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm B₁ i j).trans (hNorm T⁻¹ C hInv hC))
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm B₀ i j).trans (hNorm T₀⁻¹ C₀ hInv₀ hC₀))
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm (B₁-B₀) i j).trans
      (norm_ginibreJacobiMatrix_sub_le_of_norm_le T T₀ C C₀ hT hT₀ hK₀ hInv hInv₀ hC hC₀))

theorem norm_ginibreJacobiMatrix_sub_le (T T₀ : A) (C C₀ : W)
    (hT : IsUnit T.det) (hT₀ : IsUnit T₀.det) {K : ℝ} (hK : 0≤K)
    (hInv : ‖T⁻¹‖≤K) (hInv₀ : ‖T₀⁻¹‖≤K) (hC : ‖C‖≤1) (hC₀ : ‖C₀‖≤1) :
    ‖Cᴴ*T⁻¹*C-C₀ᴴ*T₀⁻¹*C₀‖≤K^2*‖T-T₀‖+2*K*‖C-C₀‖ := by
  simpa only [one_pow,one_mul,mul_one] using
    norm_ginibreJacobiMatrix_sub_le_of_norm_le T T₀ C C₀ hT hT₀ hK hInv hInv₀ hC hC₀

theorem norm_det_ginibreJacobiMatrix_sub_le (T T₀ : A) (C C₀ : W)
    (hT : IsUnit T.det) (hT₀ : IsUnit T₀.det) {K : ℝ} (hK : 1≤K)
    (hInv : ‖T⁻¹‖≤K) (hInv₀ : ‖T₀⁻¹‖≤K) (hC : ‖C‖≤1) (hC₀ : ‖C₀‖≤1) :
    ‖(Cᴴ*T⁻¹*C).det-(C₀ᴴ*T₀⁻¹*C₀).det‖≤
      ((Fintype.card F).factorial:ℝ)*(Fintype.card F:ℝ)*
        (K^2*‖T-T₀‖+2*K*‖C-C₀‖)*K^(Fintype.card F) := by
  simpa only [one_pow,one_mul,mul_one] using
    norm_det_ginibreJacobiMatrix_sub_le_of_norm_le T T₀ C C₀ hT hT₀ hK le_rfl hInv hInv₀ hC hC₀

theorem norm_div_det_ginibreJacobiMatrix_sub_one_le (T T₀ : A) (C C₀ : W)
    (hT : IsUnit T.det) (hT₀ : IsUnit T₀.det) {K η : ℝ} (hK : 1≤K) (hη : 0<η)
    (hInv : ‖T⁻¹‖≤K) (hInv₀ : ‖T₀⁻¹‖≤K) (hC : ‖C‖≤1) (hC₀ : ‖C₀‖≤1)
    (hDet : η≤‖(C₀ᴴ*T₀⁻¹*C₀).det‖) :
    ‖(Cᴴ*T⁻¹*C).det/(C₀ᴴ*T₀⁻¹*C₀).det-1‖≤
      (((Fintype.card F).factorial:ℝ)*(Fintype.card F:ℝ)*
        (K^2*‖T-T₀‖+2*K*‖C-C₀‖)*K^(Fintype.card F))/η := by
  let d := (C₀ᴴ*T₀⁻¹*C₀).det
  have hd : d≠0 := norm_pos_iff.mp (hη.trans_le hDet)
  rw [← div_self hd,← sub_div,norm_div]
  exact (div_le_div_of_nonneg_right
    (norm_det_ginibreJacobiMatrix_sub_le T T₀ C C₀ hT hT₀ hK hInv hInv₀ hC hC₀)
    (norm_nonneg d)).trans
    (div_le_div_of_nonneg_left (by have : 0≤K := zero_le_one.trans hK; positivity) hη hDet)

end NHBandPoisson
