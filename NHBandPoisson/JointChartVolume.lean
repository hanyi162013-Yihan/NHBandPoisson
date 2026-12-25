module

public import NHBandPoisson.JointSquareSpectralJacobian

/-! The square chart parameters are a permutation and product splitting
of independent complex coordinates. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {n : ℕ}

def jointSplitIndexEquiv (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) :
    ((Fin (n+1) ⊕ Fin n) ⊕ JointOffPivotEntry S) ≃ JointSupportedEntry S where
  toFun p := p.elim (Sum.elim (jointDiagonalEntry S hS) (jointForwardEntry S hS))
    (fun q ↦ ⟨q.val,q.property.1⟩)
  invFun q :=
    if hD : q.val.1=q.val.2 then .inl (.inl q.val.1)
    else if hF : q.val.1.val+1=q.val.2.val then
      .inl (.inr ⟨q.val.1.val,by have := q.val.2.isLt; omega⟩)
    else .inr ⟨q.val,⟨q.property,fun h ↦ h.elim hD hF⟩⟩
  left_inv p := by
    rcases p with (i | e) | q
    · simp [jointDiagonalEntry]
    · have h : e.castSucc≠e.succ := fun he ↦ by
        have hh := congrArg Fin.val he
        simp only [Fin.val_castSucc,Fin.val_succ] at hh
        omega
      simp [jointForwardEntry,h]
    · have hD : q.val.1≠q.val.2 := fun h ↦ q.property.2 (Or.inl h)
      have hF : q.val.1.val+1≠q.val.2.val := fun h ↦ q.property.2 (Or.inr h)
      simp [hD,hF]
  right_inv q := by
    by_cases hD : q.val.1=q.val.2
    · simp only [hD,dite_true,ite_true,Sum.elim_inl,jointDiagonalEntry]
      exact Subtype.ext (Prod.ext hD.symm rfl)
    · by_cases hF : q.val.1.val+1=q.val.2.val
      · simp only [hD,dite_eq_left hF,dite_eq_right hD,ite_eq_right hD,Sum.elim_inl,Sum.elim_inr,
          jointForwardEntry]
        exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hF))
      · simp [hD,hF]

theorem measurePreserving_jointSplitChartEntryEquiv (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) :
    MeasurePreserving (jointSplitChartEntryEquiv S hS) volume volume := by
  let I := (Fin (n+1) ⊕ Fin n) ⊕ JointOffPivotEntry S
  let J := Fin (n+1) ⊕ Fin n
  let E := jointSplitIndexEquiv S hS
  let e := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) E.symm
  let t := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ↦ ℂ)
  let u := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ↦ ℂ)
  have he := volume_measurePreserving_piCongrLeft (fun _ : I ↦ ℂ) E.symm
  have ht := volume_measurePreserving_sumPiEquivProdPi (fun _ : I ↦ ℂ)
  have hu := volume_measurePreserving_sumPiEquivProdPi (fun _ : J ↦ ℂ)
  have h := (hu.prod (MeasurePreserving.id _)).comp (ht.comp he)
  have hEq : (jointSplitChartEntryEquiv S hS : _ → _)=(Prod.map u id) ∘ t ∘ e := by
    funext y
    apply Prod.ext
    · apply Prod.ext
      · funext i
        change Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ)
          (fun j ↦ y (jointDiagonalEntry S hS j.castSucc))
          (y (jointDiagonalEntry S hS (Fin.last n))) i=e y (.inl (.inl i))
        rw [piCongrLeft_complex_apply E]
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last]
          rfl
        · rw [Fin.snoc_castSucc]
          rfl
      · funext j
        change y (jointForwardEntry S hS j)=e y (.inl (.inr j))
        rw [piCongrLeft_complex_apply E]
        rfl
    · funext q
      change y ⟨q.val,q.property.1⟩=e y (.inr q)
      rw [piCongrLeft_complex_apply E]
      rfl
  exact hEq.symm ▸ h

def jointSplitSpectralCoordinates (S : Fin (n+1) → Fin (n+1) → Prop)
    (x : JointSplitChartCoordinates S) : (ℂ × (Fin n → ℂ)) × ((Fin n → ℂ) × (JointOffPivotEntry S → ℂ)) :=
  ((x.1.1 (Fin.last n),x.1.1 ∘ Fin.castSucc),(x.1.2,x.2))

theorem measurePreserving_jointSplitSpectralCoordinates (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] :
    MeasurePreserving (jointSplitSpectralCoordinates S) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) (Fin.last n)
  let E := ℂ × (Fin n → ℂ)
  let R := Fin n → ℂ
  let F := JointOffPivotEntry S → ℂ
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) (Fin.last n)
  have h := (MeasureTheory.measurePreserving_prodAssoc (volume : Measure E) (volume : Measure R)
      (volume : Measure F)).comp ((he.prod (MeasurePreserving.id _)).prod (MeasurePreserving.id _))
  have hEq : jointSplitSpectralCoordinates S =
      (MeasurableEquiv.prodAssoc (α := E) (β := R) (γ := F)) ∘ (Prod.map (Prod.map e id) id) := by
    funext x
    have hh : e x.1.1=(x.1.1 (Fin.last n),x.1.1 ∘ Fin.castSucc) := by
      apply Prod.ext
      · rfl
      · funext j
        change x.1.1 ((Fin.last n).succAbove j)=x.1.1 j.castSucc
        rw [Fin.succAbove_last_apply]
    change _=(e x.1.1,(x.1.2,x.2))
    rw [hh]
    rfl
  exact hEq.symm ▸ h

end NHBandPoisson
