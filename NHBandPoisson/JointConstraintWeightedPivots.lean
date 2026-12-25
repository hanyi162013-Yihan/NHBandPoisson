module

public import NHBandPoisson.JointConstraintPathPivots
public import Mathlib.Data.Matrix.Mul

/-! Scaling a pivot entry by its two line coordinates conjugates the
joint constraint map to the ordinary incidence map. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {K I : Type*} [Field K] {n : ℕ}

noncomputable def jointCoordinateScaleEquiv (a : I → K) (ha : ∀ i, a i≠0) :
    (I → K) ≃ₗ[K] (I → K) where
  toFun x i := a i*x i
  invFun x i := (a i)⁻¹*x i
  left_inv x := by
    funext i
    change (a i)⁻¹*(a i*x i)=x i
    rw [← mul_assoc,inv_mul_cancel₀ (ha i),one_mul]
  right_inv x := by
    funext i
    change a i*((a i)⁻¹*x i)=x i
    rw [← mul_assoc,mul_inv_cancel₀ (ha i),one_mul]
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' c x := by
    funext i
    change a i*(c*x i)=c*(a i*x i)
    exact mul_left_comm _ _ _

@[simp] theorem jointCoordinateScaleEquiv_apply (a : I → K) (ha : ∀ i, a i≠0)
    (x : I → K) (i : I) : jointCoordinateScaleEquiv a ha x i=a i*x i := rfl

noncomputable def jointPathEntryScale (l r : Fin (n+1) → K) (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0) :
    JointPathPivotCoordinates K n ≃ₗ[K] JointPathPivotCoordinates K n :=
  (jointCoordinateScaleEquiv (fun i ↦ l i*r i) (fun i ↦ mul_ne_zero (hl i) (hr i))).prodCongr
    (jointCoordinateScaleEquiv (fun e ↦ l e.castSucc*r e.succ) (fun e ↦ mul_ne_zero (hl _) (hr _)))

noncomputable def jointPathResidualScale (l r : Fin (n+1) → K) (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0) :
    JointPathPivotCoordinates K n ≃ₗ[K] JointPathPivotCoordinates K n :=
  (jointCoordinateScaleEquiv (fun i ↦ (l i)⁻¹) (fun i ↦ inv_ne_zero (hl i))).prodCongr
    (jointCoordinateScaleEquiv (fun e ↦ (r e.castSucc)⁻¹) (fun e ↦ inv_ne_zero (hr _)))

noncomputable def jointPathPivotAction (l r : Fin (n+1) → K) (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0) :
    JointPathPivotCoordinates K n ≃ₗ[K] JointPathPivotCoordinates K n :=
  ((jointPathEntryScale l r hl hr).trans jointPathPivotIncidenceEquiv).trans (jointPathResidualScale l r hl hr)

def jointPathPivotMatrix (p : JointPathPivotCoordinates K n) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of fun i j ↦
    if i=j then p.1 i
    else if h : i.val+1=j.val then p.2 ⟨i.val,by have := j.isLt; omega⟩ else 0

def jointPathReducedAction (l r : Fin (n+1) → K) (H : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    JointPathPivotCoordinates K n :=
  (H*ᵥr,(l ᵥ*H) ∘ Fin.castSucc)

theorem jointPathPivotMatrix_row (p : JointPathPivotCoordinates K n) (r : Fin (n+1) → K) (i : Fin (n+1)) :
    (jointPathPivotMatrix p*ᵥr) i=
      p.1 i*r i+Fin.lastCases 0 (fun e ↦ p.2 e*r e.succ) i := by
  unfold Matrix.mulVec dotProduct
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_comm]
  simp only [jointPathPivotMatrix,Matrix.of_apply,ite_true]
  congr 1
  refine Fin.lastCases ?_ (fun e ↦ ?_) i
  · rw [Fin.lastCases_last]
    apply Finset.sum_eq_zero
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    have he : ¬n+1=j.val := by have := j.isLt; omega
    simp [Ne.symm hne,he]
  · rw [Fin.lastCases_castSucc,Finset.sum_eq_single e.succ]
    · have hne : e.castSucc≠e.succ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc,Fin.val_succ] at hv
        omega
      simp [hne]
    · intro j hj hne
      have hD := (Finset.mem_erase.mp hj).1
      have hN : ¬e.val+1=j.val := fun h ↦ hne (Fin.ext h.symm)
      simp [Ne.symm hD,hN]
    · intro h
      have hne : e.succ≠e.castSucc := by
        intro he
        have hv := congrArg Fin.val he
        simp only [Fin.val_castSucc,Fin.val_succ] at hv
        omega
      exact (h (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩)).elim

theorem jointPathPivotMatrix_col (p : JointPathPivotCoordinates K n) (l : Fin (n+1) → K) (e : Fin n) :
    (l ᵥ*jointPathPivotMatrix p) e.castSucc=
      l e.castSucc*p.1 e.castSucc+
      jointPathPivotPrevious (fun f ↦ l f.castSucc*p.2 f) e := by
  unfold Matrix.vecMul dotProduct
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e.castSucc),add_comm]
  simp only [jointPathPivotMatrix,Matrix.of_apply,ite_true]
  congr 1
  unfold jointPathPivotPrevious
  by_cases he : 0 < e.val
  · rw [dite_eq_left he]
    let f : Fin n := ⟨e.val-1,by have := e.isLt; omega⟩
    have hF : f.castSucc.val+1=e.castSucc.val := by simp only [f,Fin.val_castSucc]; omega
    rw [Finset.sum_eq_single f.castSucc]
    · have hne : f.castSucc≠e.castSucc := by
        intro h
        have hv := congrArg Fin.val h
        omega
      simp only [hne,ite_false,dite_eq_left hF]
      rfl
    · intro i hi hne
      have hNo : ¬i.val+1=e.val := fun h ↦ hne (Fin.ext (by simp only [f,Fin.val_castSucc]; omega))
      simp [(Finset.mem_erase.mp hi).1,hNo]
    · intro h
      have hne : f.castSucc≠e.castSucc := by
        intro he'
        have hv := congrArg Fin.val he'
        omega
      exact (h (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩)).elim
  · rw [dite_eq_right he]
    apply Finset.sum_eq_zero
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    have hNo : ¬i.val+1=e.val := by omega
    simp [hne,hNo]

theorem jointPathReducedAction_pivotMatrix (l r : Fin (n+1) → K)
    (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0) (p : JointPathPivotCoordinates K n) :
    jointPathReducedAction l r (jointPathPivotMatrix p)=jointPathPivotAction l r hl hr p := by
  apply Prod.ext
  · funext i
    change (jointPathPivotMatrix p*ᵥ r) i=_
    rw [jointPathPivotMatrix_row]
    refine Fin.lastCases ?_ (fun e ↦ ?_) i <;>
      simp only [jointPathPivotAction,jointPathEntryScale,jointPathResidualScale,jointCoordinateScaleEquiv_apply,
        LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,jointPathPivotIncidenceEquiv,
        LinearEquiv.ofBijective_apply,jointPathPivotIncidence,LinearMap.coe_mk,AddHom.coe_mk,
        jointPathPivotRowSum,Fin.lastCases_last,Fin.lastCases_castSucc,add_zero]
    · field_simp [hl]
    · field_simp [hl]
  · funext e
    change (l ᵥ*jointPathPivotMatrix p) e.castSucc=_
    rw [jointPathPivotMatrix_col]
    by_cases he : 0 < e.val
    all_goals
      simp only [jointPathPivotAction,jointPathEntryScale,jointPathResidualScale,jointCoordinateScaleEquiv_apply,
        LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,jointPathPivotIncidenceEquiv,
        LinearEquiv.ofBijective_apply,jointPathPivotIncidence,LinearMap.coe_mk,AddHom.coe_mk,
        jointPathPivotTrimmedColSum,jointPathPivotPrevious,he,dite_true,dite_false]
    · have hf : (⟨e.val-1,by have := e.isLt; omega⟩ : Fin n).succ=e.castSucc := Fin.ext (by simp; omega)
      rw [hf]
      field_simp [hr]
    · field_simp [hr]
      ring

end NHBandPoisson
