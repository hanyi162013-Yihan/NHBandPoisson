module

public import NHBandPoisson.GinibreJacobiBorderStability
public import NHBandPoisson.GinibreL2InversePerturbation

/-! The normalized edge-compression Jacobian is the determinant of the
mean inverse mass. It is close to one on a height tube and has a rank-wise
bound in terms of the inverse frame heights. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "M" => Matrix J J ℂ

def ginibreCycleInverseMassMean (l : ℕ) (H : Fin (l+1) → M) : M :=
  (((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ i, (H i*(H i)ᴴ)⁻¹

theorem norm_ginibreCycleInverseMassMean_sub_one_le (l : ℕ) (H : Fin (l+1) → M)
    {t : ℝ} (ht : 0≤t) (hSmall : t≤1/12) (hH : ∀ i, ‖H i-1‖≤t) :
    ‖ginibreCycleInverseMassMean l H-1‖≤12*t := by
  let F (i : Fin (l+1)) := H i*(H i)ᴴ
  let c := (((l+1:ℕ):ℝ)⁻¹:ℝ)
  have hL : 0<((l+1:ℕ):ℝ) := by positivity
  have hc : 0≤c := inv_nonneg.mpr hL.le
  have hI : (1:M)⁻¹=1 := inv_one
  have hF (i : Fin (l+1)) : ‖F i-1‖≤3*t := by
    have hAdj : ‖(H i)ᴴ-1‖=‖H i-1‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose (H i-1),Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
    have hU : ‖(H i)ᴴ‖≤1+t := by
      rw [Matrix.l2_opNorm_conjTranspose,
        show H i=(1:M)+(H i-1) by abel]
      exact (norm_add_le _ _).trans (by rw [norm_one]; gcongr; exact hH i)
    have he : F i-1=(H i-1)*(H i)ᴴ+((H i)ᴴ-1) := by unfold F; noncomm_ring
    rw [he]
    calc
      _ ≤ ‖H i-1‖*‖(H i)ᴴ‖+‖(H i)ᴴ-1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ t*(1+t)+t := by rw [hAdj]; gcongr <;> exact hH i
      _ ≤ _ := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hSmall),ht]
  have hInv (i : Fin (l+1)) : ‖(F i)⁻¹-1‖≤12*t := by
    have hi := isUnit_det_ginibrePerturbed_and_inverse_le (1:M) (F i) (by simp)
      (show (1/2:ℝ)<1 by norm_num) (by
        simpa only [hI,norm_one,one_mul] using (hF i).trans (by linarith only [hSmall]))
    have hN : ‖(F i)⁻¹‖≤2 := by
      simpa only [hI,norm_one,mul_one,show (1-(1/2:ℝ))⁻¹=2 by norm_num] using hi.2
    have hN₀ : ‖(1:M)⁻¹‖≤2 := by rw [hI,norm_one]; norm_num
    have hh := norm_ginibreMatrixInverse_sub_inverse_le (F i) 1 hi.1 (by simp)
      (show 0≤(2:ℝ) by norm_num) hN hN₀
    rw [hI] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hF i) (sq_nonneg _)).trans_eq (by ring))
  have hC : c • (∑ _ : Fin (l+1), (1:M))=1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    unfold c
    rw [inv_mul_cancel₀ hL.ne',one_smul]
  have he : ginibreCycleInverseMassMean l H-1=c • (∑ i, ((F i)⁻¹-1)) := by
    rw [Finset.sum_sub_distrib,smul_sub,hC]
    rfl
  rw [he,norm_smul,Real.norm_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hInv i)) hc |>.trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  unfold c
  rw [inv_mul_cancel₀ hL.ne',one_mul]

theorem norm_det_ginibreCycleInverseMassMean_sub_one_le (l : ℕ) (H : Fin (l+1) → M)
    {t : ℝ} (ht : 0≤t) (hSmall : t≤1/12) (hH : ∀ i, ‖H i-1‖≤t) :
    ‖(ginibreCycleInverseMassMean l H).det-1‖≤
      ((Fintype.card J).factorial:ℝ)*(Fintype.card J:ℝ)*(12*t)*2^(Fintype.card J) := by
  let B := ginibreCycleInverseMassMean l H
  have hB := norm_ginibreCycleInverseMassMean_sub_one_le l H ht hSmall hH
  have hN : ‖B‖≤2 := by
    rw [show B=(B-1)+1 by abel]
    apply (norm_add_le _ _).trans
    rw [norm_one]
    linarith only [hB,hSmall]
  rw [← Matrix.det_one (n:=J) (R:=ℂ)]
  exact norm_det_sub_det_le_of_entries B 1 2 (12*t) (by norm_num) (by positivity)
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm B i j).trans hN)
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm (1:M) i j).trans (by rw [norm_one]; norm_num))
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm (B-1) i j).trans hB)

end NHBandPoisson
