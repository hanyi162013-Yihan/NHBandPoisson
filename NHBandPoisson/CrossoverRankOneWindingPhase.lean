module

public import NHBandPoisson.GinibreFlatAngularTraceReality
public import NHBandPoisson.CrossoverRankOneWinding

/-! Reflection of the flat site-edge operator evaluates its linear
angular trace. This gives the sign of each winding in Section 16. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "A" => Matrix S S ℂ

private theorem shift_entry (i j : J) :
    ginibreForwardShiftComplex (l+1) i j=if j=i+1 then 1 else 0 := by
  unfold ginibreForwardShiftComplex Equiv.Perm.permMatrix
  simp [finRotate_apply,eq_comm]

private theorem theta_entry (i j : J) :
    ginibreFlatEdgeTheta (l+1) i j=(1/3:ℂ)*
      ((if j=i-1 then 1 else 0)-(if j=i then 1 else 0)) := by
  have he : i=j+1 ↔ j=i-1 := ⟨fun h ↦ by rw [h]; abel,fun h ↦ by rw [h]; abel⟩
  simp [ginibreFlatEdgeTheta,Matrix.one_apply,shift_entry,he,eq_comm (a:=i) (b:=j),Complex.real_smul]

private theorem kernel_entry (i j : J) :
    ginibreFlatEdgeKernel (l+1) i j=(4/9:ℂ)*(if j=i then 1 else 0)+
      (1/9:ℂ)*(if j=i+1 then 1 else 0)+(1/9:ℂ)*(if j=i-1 then 1 else 0) := by
  have he : i=j+1 ↔ j=i-1 := ⟨fun h ↦ by rw [h]; abel,fun h ↦ by rw [h]; abel⟩
  simp only [ginibreFlatEdgeKernel,ginibreCycleAveragingComplex,Matrix.smul_apply,Matrix.add_apply,
    Matrix.transpose_apply,shift_entry,he,Matrix.one_apply,eq_comm (a:=i) (b:=j),Complex.real_smul,
    smul_eq_mul]
  push_cast
  ring

private def siteEdgeReflection : Equiv.Perm S :=
  Equiv.sumCongr
    ⟨fun i ↦ 1-i,fun i ↦ 1-i,fun i ↦ sub_sub_cancel 1 i,fun i ↦ sub_sub_cancel 1 i⟩
    ⟨fun i ↦ -i,fun i ↦ -i,neg_neg,neg_neg⟩

private def siteEdgeSign : S → ℂ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)

private theorem theta_reflection (i j : J) :
    ginibreFlatEdgeTheta (l+1) (1-i) (-j)= -ginibreFlatEdgeTheta (l+1) i j := by
  have h₁ : -j=1-i-1 ↔ j=i := by rw [show 1-i-1= -i by abel,neg_inj]
  have h₂ : -j=1-i ↔ j=i-1 := by rw [show 1-i= -(i-1) by abel,neg_inj]
  rw [theta_entry,theta_entry,if_congr h₁ rfl rfl,if_congr h₂ rfl rfl]
  ring

private theorem kernel_reflection (i j : J) :
    ginibreFlatEdgeKernel (l+1) (-i) (-j)=ginibreFlatEdgeKernel (l+1) i j := by
  have h₁ : -j= -i+1 ↔ j=i-1 := by rw [show -i+1= -(i-1) by abel,neg_inj]
  have h₂ : -j= -i-1 ↔ j=i+1 := by rw [show -i-1= -(i+1) by abel,neg_inj]
  rw [kernel_entry,kernel_entry,if_congr neg_inj rfl rfl,if_congr h₁ rfl rfl,if_congr h₂ rfl rfl]
  ring

private theorem flatInverse_reflection (a : ℂ) (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let e := siteEdgeReflection (l:=l)
    let D : A := Matrix.diagonal siteEdgeSign
    G⁻¹.submatrix e e=D*G⁻¹*D := by
  intro G e D
  have hD : D*D=1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    have h (i : S) : siteEdgeSign i*siteEdgeSign i=1 := by cases i <;> simp [siteEdgeSign]
    simp only [h,Matrix.diagonal_one]
  have hRef : G.submatrix e e=D*G*D := by
    ext (i|i) (j|j) <;>
      rw [Matrix.submatrix_apply,show D=Matrix.diagonal siteEdgeSign from rfl,
        Matrix.mul_diagonal,Matrix.diagonal_mul] <;>
      simp [G,e,siteEdgeReflection,siteEdgeSign,ginibreFlatAugmentedSiteEdge,
        theta_reflection,kernel_reflection,Matrix.one_apply]
    split_ifs <;> ring
  have h₁ : (G.submatrix e e)*(G⁻¹.submatrix e e)=1 := by
    rw [Matrix.submatrix_mul_equiv G G⁻¹ e e e,Matrix.mul_nonsing_inv _ hG,Matrix.submatrix_one_equiv]
  have h₂ : (G.submatrix e e)*(D*G⁻¹*D)=1 := by
    rw [hRef]
    calc
      _ = D*G*(D*D)*G⁻¹*D := by noncomm_ring
      _ = 1 := by rw [hD,Matrix.mul_one,Matrix.mul_assoc D G G⁻¹,Matrix.mul_nonsing_inv _ hG,
        Matrix.mul_one,hD]
  exact (Matrix.inv_eq_right_inv h₁).symm.trans (Matrix.inv_eq_right_inv h₂)

set_option maxHeartbeats 3600000 in
theorem ginibreFlatAngularTraceCoefficient_eq_half (k : ℕ) (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) :
    ginibreFlatAngularTraceCoefficient l k a=(k:ℂ)/2 := by
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  have hRef := flatInverse_reflection a hG
  have h₁ := congrArg (fun (B : A) ↦ B (.inl 0) (.inr 0)) hRef
  have h₂ := congrArg (fun (B : A) ↦ B (.inr 1) (.inr 0)) hRef
  simp [siteEdgeReflection,siteEdgeSign,Matrix.mul_diagonal,Matrix.diagonal_mul] at h₁ h₂
  change G⁻¹ (.inl 1) (.inr 0)= -G⁻¹ (.inl 0) (.inr 0) at h₁
  change G⁻¹ (.inr (-1)) (.inr 0)=G⁻¹ (.inr 1) (.inr 0) at h₂
  have h := congrArg (fun (B : A) ↦ B (.inr 0) (.inr 0)) (Matrix.mul_nonsing_inv G hG)
  change (G*G⁻¹) (.inr 0) (.inr 0)=1 at h
  simp only [Matrix.mul_apply,Fintype.sum_sum_type] at h
  have hL (j : J) : G (.inr 0) (.inl j)=(-star a)*(1/3:ℂ)*
      ((if j=1 then 1 else 0)-(if j=0 then 1 else 0)) := by
    have he : (0:J)=j-1 ↔ j=1 := eq_comm.trans sub_eq_zero
    change (-star a)*star (ginibreFlatEdgeTheta (l+1) j 0)=_
    have hz : (0:J)=j ↔ j=0 := eq_comm
    rw [theta_entry,if_congr he rfl rfl,if_congr hz rfl rfl,star_mul,star_sub]
    have hReal (v : J) : star (if j=v then (1:ℂ) else 0)=(if j=v then 1 else 0) := by split_ifs <;> simp
    rw [hReal,hReal]
    norm_num
    ring
  have hR (j : J) : G (.inr 0) (.inr j)=(4/9:ℂ)*(if j=0 then 1 else 0)+
      (1/9:ℂ)*(if j=1 then 1 else 0)+(1/9:ℂ)*(if j= -1 then 1 else 0) := by
    change ginibreFlatEdgeKernel (l+1) 0 j=_
    rw [kernel_entry,zero_add,zero_sub]
  change (∑ j : J, G (.inr 0) (.inl j)*G⁻¹ (.inl j) (.inr 0))+
    (∑ j : J, G (.inr 0) (.inr j)*G⁻¹ (.inr j) (.inr 0))=1 at h
  simp only [hL,hR,sub_mul,add_mul,mul_assoc,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  rw [h₂,show G⁻¹ (.inl 0) (.inr 0)= -G⁻¹ (.inl 1) (.inr 0) by rw [h₁,neg_neg]] at h
  have hHalf : G⁻¹ (.inl 1) (.inr 0)*(-star a)*(1/3:ℂ)+
      G⁻¹ (.inr 0) (.inr 0)*(2/9:ℂ)+G⁻¹ (.inr 1) (.inr 0)*(1/9:ℂ)=1/2 := by
    linear_combination h/2
  unfold ginibreFlatAngularTraceCoefficient
  change _ = (k:ℂ)/2
  linear_combination (k:ℂ)*hHalf

theorem crossoverRankOne_linearWindingPhase (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (y : J → ℝ) (m : ℤ)
    (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) :
    Complex.exp (ginibreFlatAngularTraceCoefficient l 1 a*(-Complex.I)*(∑ i, (y i:ℂ)))=
      (-1:ℂ)^m := by
  rw [ginibreFlatAngularTraceCoefficient_eq_half 1 a hG,← Complex.ofReal_sum,hy]
  push_cast
  rw [show ((1:ℂ)/2)*(-Complex.I)*(2*(Real.pi:ℂ)*(m:ℂ))=
    ((-m:ℤ):ℂ)*((Real.pi:ℂ)*Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul,Complex.exp_pi_mul_I,_root_.zpow_neg]
  have h : ((-1:ℂ)^m)⁻¹=((-1:ℂ)⁻¹)^m := by rw [_root_.inv_zpow]
  rw [h,inv_neg,inv_one]

end NHBandPoisson
