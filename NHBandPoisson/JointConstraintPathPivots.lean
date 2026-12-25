module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fin.Basic

/-! The diagonal and one directed path of adjacent entries supply
explicit pivots for the two simultaneous eigenline constraints. -/

@[expose] public section

namespace NHBandPoisson

variable {n : ℕ} {K : Type*} [Field K]

abbrev JointPathPivotCoordinates (K : Type*) (n : ℕ) := (Fin (n+1) → K) × (Fin n → K)

def jointPathPivotPrevious (x : Fin n → K) (i : Fin n) : K :=
  if hi : 0 < i.val then x ⟨i.val-1,by have := i.isLt; omega⟩ else 0

def jointPathPivotRowSum (d : Fin (n+1) → K) (x : Fin n → K) : Fin (n+1) → K :=
  fun i ↦ d i+Fin.lastCases 0 x i

def jointPathPivotTrimmedColSum (d : Fin (n+1) → K) (x : Fin n → K) : Fin n → K :=
  fun i ↦ d i.castSucc+jointPathPivotPrevious x i

def jointPathPivotIncidence : JointPathPivotCoordinates K n →ₗ[K] JointPathPivotCoordinates K n where
  toFun p := (jointPathPivotRowSum p.1 p.2,jointPathPivotTrimmedColSum p.1 p.2)
  map_add' p q := by
    apply Prod.ext
    · funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i<;>
        simp [jointPathPivotRowSum,add_add_add_comm]
    · funext i
      by_cases h : 0 < i.val<;>
        simp [jointPathPivotTrimmedColSum,jointPathPivotPrevious,h,add_add_add_comm]
  map_smul' a p := by
    apply Prod.ext
    · funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i<;> simp [jointPathPivotRowSum,mul_add]
    · funext i
      by_cases h : 0 < i.val<;> simp [jointPathPivotTrimmedColSum,jointPathPivotPrevious,h,mul_add]

theorem jointPathPivotIncidence_injective :
    Function.Injective (jointPathPivotIncidence (K := K) (n := n)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨d,x⟩ h
  have hr (i : Fin n) : d i.castSucc+x i=0 := by
    have h' := congrFun (congrArg Prod.fst h) i.castSucc
    simpa only [jointPathPivotIncidence,LinearMap.coe_mk,AddHom.coe_mk,jointPathPivotRowSum,
      Fin.lastCases_castSucc,Prod.fst_zero,Pi.zero_apply] using h'
  have hc (i : Fin n) : d i.castSucc+jointPathPivotPrevious x i=0 := by
    exact congrFun (congrArg Prod.snd h) i
  have hd (i : Fin n) : x i=jointPathPivotPrevious x i :=
    add_left_cancel ((hr i).trans (hc i).symm)
  have hx (i : Fin n) : x i=0 := by
    induction h : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      rw [hd,jointPathPivotPrevious]
      split
      · rename_i hp
        exact ih (i.val-1) (by omega) _ rfl
      · rfl
  apply Prod.ext
  · funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h' := congrFun (congrArg Prod.fst h) (Fin.last n)
      simpa only [jointPathPivotIncidence,LinearMap.coe_mk,AddHom.coe_mk,jointPathPivotRowSum,
        Fin.lastCases_last,add_zero,Prod.fst_zero,Pi.zero_apply] using h'
    · simpa only [hx j,add_zero,Prod.fst_zero,Pi.zero_apply] using hr j
  · exact funext hx

noncomputable def jointPathPivotIncidenceEquiv :
    JointPathPivotCoordinates K n ≃ₗ[K] JointPathPivotCoordinates K n :=
  LinearEquiv.ofBijective jointPathPivotIncidence
    ⟨jointPathPivotIncidence_injective,(LinearMap.injective_iff_surjective).mp jointPathPivotIncidence_injective⟩

end NHBandPoisson
