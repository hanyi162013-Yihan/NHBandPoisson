module

public import NHBandPoisson.JointSupportedEigenpairChart
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Express the joint eigenpair chart in square coordinates indexed by
the supported matrix entries. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n : ℕ}

abbrev JointSupportedEntry (S : Fin (n+1) → Fin (n+1) → Prop) :=
  {p : Fin (n+1) × Fin (n+1) // S p.1 p.2}

def jointDiagonalEntry (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) (i : Fin (n+1)) : JointSupportedEntry S :=
  ⟨(i,i),hS i i (Or.inl rfl)⟩

def jointForwardEntry (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) (e : Fin n) : JointSupportedEntry S :=
  ⟨(e.castSucc,e.succ),hS e.castSucc e.succ (Or.inr rfl)⟩

def jointChartParametersOfEntry (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) (u : JointSupportedEntry S → ℂ) :
    JointSupportedChartParameter S :=
  (fun e ↦ u (jointDiagonalEntry S hS e.castSucc),fun e ↦ u (jointForwardEntry S hS e),
    u (jointDiagonalEntry S hS (Fin.last n)),fun p ↦ u ⟨p.val,p.property.1⟩)

def jointEntriesOfChartParameters (S : Fin (n+1) → Fin (n+1) → Prop)
    (u : JointSupportedChartParameter S) (p : JointSupportedEntry S) : ℂ :=
  if hD : p.val.1=p.val.2 then Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ) u.1 u.2.2.1 p.val.1
  else if hF : p.val.1.val+1=p.val.2.val then u.2.1 ⟨p.val.1.val,by have := p.val.2.isLt; omega⟩
  else u.2.2.2 ⟨p.val,⟨p.property,fun h ↦ h.elim hD hF⟩⟩

theorem jointChartParametersOfEntry_entries (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) (u : JointSupportedChartParameter S) :
    jointChartParametersOfEntry S hS (jointEntriesOfChartParameters S u)=u := by
  apply Prod.ext
  · funext e
    simp [jointChartParametersOfEntry,jointEntriesOfChartParameters,jointDiagonalEntry]
  apply Prod.ext
  · funext e
    have hf : e.castSucc≠e.succ := by
      intro h
      have hi := congrArg Fin.val h
      simp only [Fin.val_castSucc,Fin.val_succ] at hi
      omega
    simp [jointChartParametersOfEntry,jointEntriesOfChartParameters,jointForwardEntry,hf]
  apply Prod.ext
  · simp [jointChartParametersOfEntry,jointEntriesOfChartParameters,jointDiagonalEntry]
  · funext p
    have hD : p.val.1≠p.val.2 := fun h ↦ p.property.2 (Or.inl h)
    have hF : p.val.1.val+1≠p.val.2.val := fun h ↦ p.property.2 (Or.inr h)
    simp [jointChartParametersOfEntry,jointEntriesOfChartParameters,hD,hF]

theorem jointEntriesOfChartParameters_parameters (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) (u : JointSupportedEntry S → ℂ) :
    jointEntriesOfChartParameters S (jointChartParametersOfEntry S hS u)=u := by
  funext p
  obtain ⟨⟨i,j⟩,hp⟩ := p
  by_cases hD : i=j
  · subst j
    have hd (i : Fin (n+1)) :
        Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ)
          (fun e ↦ u (jointDiagonalEntry S hS e.castSucc))
          (u (jointDiagonalEntry S hS (Fin.last n))) i =
          u (jointDiagonalEntry S hS i) := by
      refine Fin.lastCases ?_ (fun e ↦ ?_) i <;> simp
    simpa [jointEntriesOfChartParameters,jointChartParametersOfEntry,jointDiagonalEntry] using hd i
  · by_cases hF : i.val+1=j.val
    · unfold jointEntriesOfChartParameters
      rw [dite_eq_right hD,dite_eq_left hF]
      apply congrArg u
      apply Subtype.ext
      exact Prod.ext (Fin.ext rfl) (Fin.ext hF)
    · unfold jointEntriesOfChartParameters
      rw [dite_eq_right hD,dite_eq_right hF]
      rfl

def jointChartEntryEquiv (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) :
    (JointSupportedEntry S → ℂ) ≃ₗ[ℂ] JointSupportedChartParameter S where
  toFun := jointChartParametersOfEntry S hS
  invFun := jointEntriesOfChartParameters S
  left_inv := jointEntriesOfChartParameters_parameters S hS
  right_inv := jointChartParametersOfEntry_entries S hS
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def jointSquareChartNonzeroDomain (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) : Set (JointSupportedEntry S → ℂ) :=
  (jointChartEntryEquiv S hS) ⁻¹' jointSupportedNonzeroDomain S

noncomputable def jointSquareEigenpairChart (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (u : JointSupportedEntry S → ℂ) :
    JointSupportedEntry S → ℂ :=
  fun p ↦ jointSupportedEigenpairChart S (jointChartParametersOfEntry S hS u) p.val.1 p.val.2

theorem differentiableAt_jointSquareEigenpairChart (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) {u : JointSupportedEntry S → ℂ}
    (hu : u∈jointSquareChartNonzeroDomain S hS) :
    DifferentiableAt ℂ (jointSquareEigenpairChart S hS) u := by
  let e := (jointChartEntryEquiv S hS).toContinuousLinearEquiv
  have h := (differentiableAt_jointSupportedEigenpairChart S hu).comp u e.differentiableAt
  apply differentiableAt_pi.mpr
  intro p
  exact (differentiableAt_pi.mp (differentiableAt_pi.mp h p.val.1)) p.val.2

end NHBandPoisson
