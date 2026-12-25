module

public import NHBandPoisson.GinibreRingFrameEdgeOperator
public import NHBandPoisson.GinibreResetVolterra

/-! The cut-cycle inverse recovers the ring field modulo the normal frame.
The identity holds as a matrix equality and retains the actual cut. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l k : ℕ} {C : Type*}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "n" => finRotate (l+1)

private theorem sum_cycle_difference_before {A : Type*} [AddCommGroup A]
    (f : J → A) (s : J) :
    (∑ j : J, if j<s then f (n j)-f j else 0)=f s-f 0 := by
  have h (m : ℕ) (hm : m<l+1) :
      (∑ j : J, if j.val<m then f (n j)-f j else 0)=f ⟨m,hm⟩-f 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      let i : J := ⟨m,by omega⟩
      have he (j : J) : j.val=m ↔ j=i := ⟨fun h ↦ Fin.ext h,fun h ↦ congrArg Fin.val h⟩
      have hl (j : J) :
          (if j.val<m+1 then f (n j)-f j else 0)=
            (if j.val<m then f (n j)-f j else 0)+(if j.val=m then f (n j)-f j else 0) := by
        by_cases hs : j.val<m
        · simp only [hs,show j.val<m+1 by omega,show j.val≠m by omega,ite_true,ite_false,add_zero]
        · by_cases ht : j.val=m
          · simp [ht]
          · simp only [hs,ht,show ¬j.val<m+1 by omega,ite_false,add_zero]
      simp only [Nat.succ_eq_add_one,hl,he,Finset.sum_add_distrib,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      have hi : n i=(⟨m+1,hm⟩:J) := finRotate_of_lt (show m<l by omega)
      rw [ih i.isLt,hi]
      change f i-f 0+(f ⟨m+1,hm⟩-f i)=_
      abel
  exact h s.val s.isLt

theorem ginibreRingCutVolterra_rows_mul (H : J → M) (W : Matrix I C ℂ) (s : J) :
    ginibreRingBlockRows (ginibreCutVolterraMatrix H*W) s =
      (H s)ᴴ*∑ e : J, if e<s then (H e)⁻¹ᴴ*ginibreRingBlockRows W e else 0 := by
  rw [Matrix.mul_sum]
  ext a c
  change (ginibreCutVolterraMatrix H*W) (s,a) c=_
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e<s
  · simp only [ginibreCutVolterraMatrix,he,ite_true]
    rw [← Matrix.mul_assoc,Matrix.mul_apply]
    rfl
  · simp only [ginibreCutVolterraMatrix,he,ite_false,zero_mul,Finset.sum_const_zero,Matrix.mul_zero,
      Matrix.zero_apply]

theorem ginibreRingCutVolterra_difference_rows (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (W : Matrix I C ℂ) (s : J) :
    ginibreRingBlockRows (ginibreCutVolterraMatrix H*(ginibreRingFrameDifference H*W)) s =
      ginibreRingBlockRows W s-(H s)ᴴ*((H 0)⁻¹ᴴ*ginibreRingBlockRows W 0) := by
  let x (j : J) := (H j)⁻¹ᴴ*ginibreRingBlockRows W j
  rw [ginibreRingCutVolterra_rows_mul]
  have h (j : J) : (H j)⁻¹ᴴ*ginibreRingBlockRows (ginibreRingFrameDifference H*W) j=x (n j)-x j := by
    rw [ginibreRingFrameDifference_rows_mul H hH,ginibreFrameEdgeDiff,← Matrix.mul_assoc,
      ← Matrix.conjTranspose_mul,Matrix.mul_nonsing_inv _ (hH j),
      Matrix.conjTranspose_one,Matrix.one_mul]
    simp only [x,Matrix.conjTranspose_nonsing_inv]
  simp only [h,sum_cycle_difference_before,Matrix.mul_sub]
  change (H s)ᴴ*((H s)⁻¹ᴴ*ginibreRingBlockRows W s)-(H s)ᴴ*x 0=_
  rw [← Matrix.mul_assoc,← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ (hH s),
    Matrix.conjTranspose_one,Matrix.one_mul]

theorem ginibreRingCutVolterra_mul_frameDifference (H : J → M) (hH : ∀ i, IsUnit (H i).det) :
    ginibreCutVolterraMatrix H*ginibreRingFrameDifference H=
      1-ginibreRingAmplitudeFrameFromHeights H*
        ((H 0)⁻¹ᴴ*ginibreRingBlockRows (1:Matrix I I ℂ) 0) := by
  ext ⟨s,a⟩ b
  have h := ginibreRingCutVolterra_difference_rows H hH (1:Matrix I I ℂ) s
  simp only [Matrix.mul_one] at h
  have h' := congrArg (fun B : Matrix F I ℂ ↦ B a b) h
  exact h'

end NHBandPoisson
