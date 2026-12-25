module

public import NHBandPoisson.GinibreJacobiRawNormal

/-! Normalizing the raw normal columns preserves the fixed-rank
Jacobi perturbation estimate whenever their Gram matrix is near the identity. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem norm_ginibreDivGram_div_sub_one_le (b b₀ g : ℂ) {η e d : ℝ}
    (hη : 0<η) (h₀ : η≤‖b₀‖) (he : ‖b-b₀‖≤e) (hd : ‖g-1‖≤d) (hSmall : d≤1/2) :
    ‖b/g/b₀-1‖≤2*(e/η+d) := by
  have hb₀ := norm_pos_iff.mp (hη.trans_le h₀)
  have hd₀ := (norm_nonneg _).trans hd
  have he₀ := (norm_nonneg _).trans he
  have hg : (1/2:ℝ)≤‖g‖ := by
    have h := norm_add_le g (1-g)
    rw [show g+(1-g)=1 by ring,norm_one,norm_sub_rev (1:ℂ) g] at h
    linarith only [h,hd,hSmall]
  have hg₀ : g≠0 := norm_pos_iff.mp ((show (0:ℝ)<1/2 by norm_num).trans_le hg)
  have hEq : b/g/b₀-1=((b-b₀)/b₀+(1-g))/g := by
    field_simp
    ring
  rw [hEq,norm_div]
  have hNum : ‖(b-b₀)/b₀+(1-g)‖≤e/η+d := by
    apply (norm_add_le _ _).trans
    rw [norm_div,norm_sub_rev (1:ℂ) g]
    exact add_le_add ((div_le_div_of_nonneg_right he (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left he₀ hη h₀)) hd
  calc
    _ ≤ (e/η+d)/‖g‖ := div_le_div_of_nonneg_right hNum (norm_nonneg _)
    _ ≤ (e/η+d)/(1/2:ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hg
    _ = _ := by ring

variable {I F : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype F] [DecidableEq F]
local notation "A" => Matrix I I ℂ
local notation "W" => Matrix I F ℂ
local notation "B" => Matrix F F ℂ

set_option maxHeartbeats 3000000 in
theorem norm_det_ginibreNormalizedJacobi_div_sub_one_le (T T₀ : A) (C C₀ : W) (R : B)
    (hT : IsUnit T.det) (hT₀ : IsUnit T₀.det)
    {K L η : ℝ} (hK : 1≤K) (hL : 1≤L) (hη : 0<η)
    (hInv : ‖T⁻¹‖≤K) (hInv₀ : ‖T₀⁻¹‖≤K) (hC : ‖C‖≤L) (hC₀ : ‖C₀‖≤L)
    (hR : (C*R)ᴴ*(C*R)=1) (hGram₀ : C₀ᴴ*C₀=1)
    (hDet₀ : η≤‖(C₀ᴴ*T₀⁻¹*C₀).det‖) :
    let n := Fintype.card F
    let f := (n.factorial:ℝ)*(n:ℝ)
    let e := f*(L^2*K^2*‖T-T₀‖+2*L*K*‖C-C₀‖)*(K*L^2)^n
    let d := f*(2*L*‖C-C₀‖)*(L^2)^n
    d≤1/2 →
    ‖((C*R)ᴴ*T⁻¹*(C*R)).det/(C₀ᴴ*T₀⁻¹*C₀).det-1‖≤2*(e/η+d) := by
  intro n f e d hSmall
  rw [det_ginibreJacobiMatrix_normalizer_eq_div T⁻¹ C R hR]
  apply norm_ginibreDivGram_div_sub_one_le _ _ _ hη hDet₀ _ _ hSmall
  · exact norm_det_ginibreJacobiMatrix_sub_le_of_norm_le T T₀ C C₀ hT hT₀ hK hL hInv hInv₀ hC hC₀
  · have hI : IsUnit (1:A).det := by simp
    have hInvI : ‖(1:A)⁻¹‖≤1 := by simp
    have hz := norm_det_ginibreJacobiMatrix_sub_le_of_norm_le (1:A) (1:A) C C₀
      hI hI le_rfl hL hInvI hInvI hC hC₀
    simpa only [inv_one,Matrix.mul_one,hGram₀,Matrix.det_one,one_pow,mul_one,sub_self,norm_zero,
      mul_zero,zero_add,one_mul] using hz

end NHBandPoisson
