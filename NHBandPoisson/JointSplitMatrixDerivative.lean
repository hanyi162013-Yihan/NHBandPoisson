module

public import NHBandPoisson.JointConstraintFirstOrder

/-! Identify tangents of the supported matrix and the eigenvalue shift
in split joint-chart coordinates. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n : ℕ}

def jointMatrixOfEntriesLinear (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S] :
    (JointSupportedEntry S → ℂ) →ₗ[ℂ] Matrix (Fin (n+1)) (Fin (n+1)) ℂ where
  toFun := jointMatrixOfEntries S
  map_add' u v := by ext i j; by_cases h : S i j <;> simp [jointMatrixOfEntries,h]
  map_smul' c u := by ext i j; by_cases h : S i j <;> simp [jointMatrixOfEntries,h]

noncomputable def jointSplitMatrixAssembly (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) :
    JointSplitChartCoordinates S →L[ℂ] Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  ((jointMatrixOfEntriesLinear S).comp (jointSplitChartEntryEquiv S hS).symm.toLinearMap).toContinuousLinearMap

theorem jointSplitMatrixAssembly_pivot (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (p : JointPathPivotCoordinates ℂ n) :
    jointSplitMatrixAssembly S hS (p,0)=jointPathPivotMatrix p := by
  ext i j
  change jointMatrixOfEntries S
    (jointEntriesOfChartParameters S (p.1 ∘ Fin.castSucc,p.2,p.1 (Fin.last n),0)) i j=_
  by_cases hd : i=j
  · subst j
    have hs := hS i i (Or.inl rfl)
    have he : Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ) (p.1 ∘ Fin.castSucc) (p.1 (Fin.last n)) i=p.1 i := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    simpa [jointMatrixOfEntries,jointEntriesOfChartParameters,jointPathPivotMatrix,hs] using he
  · by_cases hf : i.val+1=j.val
    · have hs := hS i j (Or.inr hf)
      simp [jointMatrixOfEntries,jointEntriesOfChartParameters,jointPathPivotMatrix,hs,hd,hf]
    · by_cases hs : S i j
      · simp [jointMatrixOfEntries,jointEntriesOfChartParameters,jointPathPivotMatrix,hs,hd,hf]
      · simp [jointMatrixOfEntries,jointEntriesOfChartParameters,jointPathPivotMatrix,hs,hd,hf]

noncomputable def jointSplitChartMatrix (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (x : JointSplitChartCoordinates S) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  jointSplitMatrixAssembly S hS (jointSplitEigenpairChart S hS x)

theorem jointSplitChartMatrix_eq (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (x : JointSplitChartCoordinates S) :
    jointSplitChartMatrix S hS x=jointSupportedEigenpairChart S ((jointSplitChartPack S).symm x) := by
  let e := jointSplitChartEntryEquiv S hS
  change jointMatrixOfEntries S (e.symm (e (jointSquareEigenpairChart S hS (e.symm x))))=_
  rw [LinearEquiv.symm_apply_apply,jointMatrixOfEntries_chart]
  change jointSupportedEigenpairChart S
    ((jointChartEntryEquiv S hS) ((jointChartEntryEquiv S hS).symm ((jointSplitChartPack S).symm x)))=_
  rw [LinearEquiv.apply_symm_apply]

def jointSplitSpectral (S : Fin (n+1) → Fin (n+1) → Prop) :
    JointSplitChartCoordinates S →ₗ[ℂ] ℂ where
  toFun x := x.1.1 (Fin.last n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def jointZeroExtend (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ) where
  toFun u := Fin.snoc (α := fun _ ↦ ℂ) u 0
  map_add' u v := by funext i; refine Fin.lastCases ?_ (fun e ↦ ?_) i <;> simp
  map_smul' c u := by funext i; refine Fin.lastCases ?_ (fun e ↦ ?_) i <;> simp

def jointSplitLeftLineLinear (S : Fin (n+1) → Fin (n+1) → Prop) :
    JointSplitChartCoordinates S →ₗ[ℂ] (Fin (n+1) → ℂ) where
  toFun x := jointZeroExtend n (x.1.1 ∘ Fin.castSucc)
  map_add' _ _ := (jointZeroExtend n).map_add _ _
  map_smul' _ _ := (jointZeroExtend n).map_smul _ _

def jointSplitRightLineLinear (S : Fin (n+1) → Fin (n+1) → Prop) :
    JointSplitChartCoordinates S →ₗ[ℂ] (Fin (n+1) → ℂ) where
  toFun x := jointZeroExtend n x.1.2
  map_add' _ _ := (jointZeroExtend n).map_add _ _
  map_smul' _ _ := (jointZeroExtend n).map_smul _ _

theorem jointChartLine_eq_zeroExtend_add (u : Fin n → ℂ) :
    jointChartLine u=jointZeroExtend n u+Pi.single (Fin.last n) 1 := by
  funext i
  refine Fin.lastCases ?_ (fun e ↦ ?_) i
  · simp [jointChartLine,jointZeroExtend]
  · have h : e.castSucc≠Fin.last n := by
      intro h
      have he := congrArg Fin.val h
      simp only [Fin.val_castSucc,Fin.val_last] at he
      exact (ne_of_lt e.isLt) he
    simp [jointChartLine,jointZeroExtend,h]

theorem hasFDerivAt_jointSplitLeftLine (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (x : JointSplitChartCoordinates S) :
    HasFDerivAt (fun y : JointSplitChartCoordinates S ↦ jointChartLine (y.1.1 ∘ Fin.castSucc))
      (jointSplitLeftLineLinear S).toContinuousLinearMap x := by
  simp_rw [jointChartLine_eq_zeroExtend_add]
  let L : JointSplitChartCoordinates S →L[ℂ] (Fin (n+1) → ℂ) :=
    (jointSplitLeftLineLinear S).toContinuousLinearMap
  let c : Fin (n+1) → ℂ := Pi.single (Fin.last n) 1
  change HasFDerivAt (fun y : JointSplitChartCoordinates S ↦ L y+c) L x
  exact (hasFDerivAt_add_const_iff (f:=fun y : JointSplitChartCoordinates S ↦ L y) (f':=L) (x:=x) c).mpr
    L.hasFDerivAt

theorem hasFDerivAt_jointSplitRightLine (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (x : JointSplitChartCoordinates S) :
    HasFDerivAt (fun y : JointSplitChartCoordinates S ↦ jointChartLine y.1.2)
      (jointSplitRightLineLinear S).toContinuousLinearMap x := by
  simp_rw [jointChartLine_eq_zeroExtend_add]
  let L : JointSplitChartCoordinates S →L[ℂ] (Fin (n+1) → ℂ) :=
    (jointSplitRightLineLinear S).toContinuousLinearMap
  let c : Fin (n+1) → ℂ := Pi.single (Fin.last n) 1
  change HasFDerivAt (fun y : JointSplitChartCoordinates S ↦ L y+c) L x
  exact (hasFDerivAt_add_const_iff (f:=fun y : JointSplitChartCoordinates S ↦ L y) (f':=L) (x:=x) c).mpr
    L.hasFDerivAt

end NHBandPoisson
