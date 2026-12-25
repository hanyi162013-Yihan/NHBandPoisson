module

public import NHBandPoisson.CrossoverStaircaseMinor
public import NHBandPoisson.GinibreCycleFourier

/-! The causal staircase inverts the cut cycle gradient up to
the two constant-mode terms at the cut. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ

private theorem ginibreForwardShiftComplex_apply_eq (i j : J) :
    ginibreForwardShiftComplex (l+1) i j=if finRotate (l+1) i=j then 1 else 0 := by
  change (if some (finRotate (l+1) i)=some j then (1:ℂ) else 0)=_
  simp only [Option.some.injEq]

private theorem sub_crossoverStaircase_rotate (i j : J) :
    crossoverStaircaseMinor id id (finRotate (l+1) i) j-crossoverStaircaseMinor id id i j =
      (1:M) i j-(if i=Fin.last l then 1 else 0) := by
  by_cases hi : i=Fin.last l
  · subst i
    rw [finRotate_last]
    by_cases hj : j=Fin.last l
    · subst j
      simp [crossoverStaircaseMinor]
    · have ht : j<Fin.last l := lt_of_le_of_ne j.le_last hj
      simp [crossoverStaircaseMinor,Matrix.one_apply,hj,Ne.symm hj,ht]
  · have hNext : (finRotate (l+1) i : ℕ)=i.val+1 := coe_finRotate_of_ne_last hi
    have hLess : j < finRotate (l+1) i ↔ j ≤ i := by
      change j.val < (finRotate (l+1) i).val ↔ j.val ≤ i.val
      rw [hNext]
      omega
    by_cases hij : i=j
    · subst j
      simp [crossoverStaircaseMinor,hLess,hi]
    · have hEq : j ≤ i ↔ j < i := ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hij),le_of_lt⟩
      simp only [crossoverStaircaseMinor,id_eq,hLess,hEq,sub_self,
        Matrix.one_apply_ne hij,hi,ite_false]

/-- The rank-one correction is supported on the last row of the cut. -/
theorem cycleDifference_mul_crossoverStaircaseMinor :
    (ginibreForwardShiftComplex (l+1)-1)*crossoverStaircaseMinor (id:J→J) id =
      (1:M)-Matrix.of (fun (i : J) (_ : J) ↦ if i=Fin.last l then (1:ℂ) else 0) := by
  ext i j
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,Matrix.mul_apply]
  simp only [ginibreForwardShiftComplex_apply_eq,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.sub_apply,Matrix.of_apply]
  exact sub_crossoverStaircase_rotate i j

private theorem sub_crossoverStaircase_rotate_symm (i j : J) :
    crossoverStaircaseMinor id id i ((finRotate (l+1)).symm j)-crossoverStaircaseMinor id id i j =
      (1:M) i j-(if j=0 then 1 else 0) := by
  by_cases hj : j=0
  · subst j
    have hLast : (finRotate (l+1)).symm 0=Fin.last l :=
      (Equiv.symm_apply_eq _).mpr (finRotate_last).symm
    rw [hLast]
    by_cases hi : i=0
    · subst i
      simp [crossoverStaircaseMinor]
    · have hPos : 0 < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
      simp [crossoverStaircaseMinor,Matrix.one_apply,hi,hPos,not_lt_of_ge i.le_last]
  · let u := (finRotate (l+1)).symm j
    have hu : u≠Fin.last l := by
      intro h
      apply hj
      have hJ : finRotate (l+1) u=j := Equiv.apply_symm_apply _ _
      simpa only [h,finRotate_last] using hJ.symm
    have hNext : j.val=u.val+1 := by
      simpa only [u,Equiv.apply_symm_apply] using coe_finRotate_of_ne_last hu
    have hLess : u < i ↔ j ≤ i := by
      change u.val < i.val ↔ j.val ≤ i.val
      rw [hNext]
      omega
    change crossoverStaircaseMinor id id i u-crossoverStaircaseMinor id id i j=_
    by_cases hij : i=j
    · subst i
      simp [crossoverStaircaseMinor,hLess,hj]
    · have hEq : j ≤ i ↔ j < i := ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hij),le_of_lt⟩
      simp [crossoverStaircaseMinor,Matrix.one_apply,hj,hij,hLess,hEq]

/-- In the other order the correction is supported on the first column. -/
theorem crossoverStaircaseMinor_mul_cycleDifference :
    crossoverStaircaseMinor (id:J→J) id*(ginibreForwardShiftComplex (l+1)-1) =
      (1:M)-Matrix.of (fun (_ : J) (j : J) ↦ if j=0 then (1:ℂ) else 0) := by
  ext i j
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,Matrix.mul_apply]
  simp only [ginibreForwardShiftComplex_apply_eq,(finRotate (l+1)).apply_eq_iff_eq_symm_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.sub_apply,Matrix.of_apply]
  exact sub_crossoverStaircase_rotate_symm i j

theorem cycleDifference_mul_crossoverStaircaseMinor_mul_of_sum_zero {K : Type*}
    (A : Matrix J K ℂ) (hA : ∀ j, (∑ i,A i j)=0) :
    (ginibreForwardShiftComplex (l+1)-1)*crossoverStaircaseMinor (id:J→J) id*A=A := by
  rw [cycleDifference_mul_crossoverStaircaseMinor,Matrix.sub_mul,Matrix.one_mul]
  have h : Matrix.of (fun (i : J) (_ : J) ↦ if i=Fin.last l then (1:ℂ) else 0)*A=0 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i=Fin.last l <;> simp [hi,hA]
  rw [h,sub_zero]

theorem mul_crossoverStaircaseMinor_mul_cycleDifference_of_sum_zero {K : Type*}
    (A : Matrix K J ℂ) (hA : ∀ i, (∑ j,A i j)=0) :
    A*crossoverStaircaseMinor (id:J→J) id*(ginibreForwardShiftComplex (l+1)-1)=A := by
  rw [Matrix.mul_assoc,crossoverStaircaseMinor_mul_cycleDifference,Matrix.mul_sub,Matrix.mul_one]
  have h : A*Matrix.of (fun (_ : J) (j : J) ↦ if j=0 then (1:ℂ) else 0)=0 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j=0 <;> simp [hj,hA]
  rw [h,sub_zero]

/-- The inverse in the two complementary frames is the compression of
the weighted staircase. The cut correction vanishes on the image of the
gradient and the normal columns are killed by the gradient. -/
theorem inv_crossover_weightedCycleDifference_compression {K : Type*} [Fintype K] [DecidableEq K]
    (H : M) (hH : IsUnit H.det) (Q Y : Matrix J K ℂ)
    (hY : Yᴴ*Y=1) (hSum : ∀ j, (∑ i,(H⁻¹*Y) i j)=0)
    (hQ : let G := H*(ginibreForwardShiftComplex (l+1)-1)*H⁻¹
      G*Q*Qᴴ=G) :
    let G := H*(ginibreForwardShiftComplex (l+1)-1)*H⁻¹
    let C := H*crossoverStaircaseMinor (id:J→J) id*H⁻¹
    (Yᴴ*G*Q)⁻¹=Qᴴ*C*Y := by
  intro G C
  have hGY : G*C*Y=Y := by
    calc
      _ = H*((ginibreForwardShiftComplex (l+1)-1)*
          crossoverStaircaseMinor (id:J→J) id*(H⁻¹*Y)) := by
        unfold G C
        simp only [Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul_cancel_left H _ hH]
      _ = H*(H⁻¹*Y) := by rw [cycleDifference_mul_crossoverStaircaseMinor_mul_of_sum_zero _ hSum]
      _ = Y := Matrix.mul_nonsing_inv_cancel_left H Y hH
  apply Matrix.inv_eq_right_inv
  calc
    _ = Yᴴ*(G*Q*Qᴴ)*(C*Y) := by simp only [Matrix.mul_assoc]
    _ = Yᴴ*(G*C*Y) := by rw [show G*Q*Qᴴ=G from hQ]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hGY,hY]

end NHBandPoisson
