module

public import NHBandPoisson.JointConstraintChartSmooth

/-! Coordinates for the left and right projective lines, the eigenvalue,
and the entries outside the fixed constraint pivots. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n : ℕ}

def JointScalarPivot (i j : Fin (n+1)) : Prop := i=j ∨ i.val+1=j.val

instance (i j : Fin (n+1)) : Decidable (JointScalarPivot i j) :=
  inferInstanceAs (Decidable (i=j ∨ i.val+1=j.val))

abbrev JointOffPivotEntry (S : Fin (n+1) → Fin (n+1) → Prop) :=
  {p : Fin (n+1) × Fin (n+1) // S p.1 p.2 ∧ ¬JointScalarPivot p.1 p.2}

abbrev JointSupportedChartParameter (S : Fin (n+1) → Fin (n+1) → Prop) :=
  (Fin n → ℂ) × (Fin n → ℂ) × ℂ × (JointOffPivotEntry S → ℂ)

def jointOffPivotExtension (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (b : JointOffPivotEntry S → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ if h : S i j ∧ ¬JointScalarPivot i j then b ⟨(i,j),h⟩ else 0

def jointChartLine (a : Fin n → ℂ) : Fin (n+1) → ℂ :=
  Fin.snoc a 1

theorem jointChartLine_nonzero {a : Fin n → ℂ} (ha : ∀ i, a i≠0) :
    ∀ i, jointChartLine a i≠0 := fun i ↦ Fin.lastCases
      (by simp [jointChartLine]) (fun j ↦ by simpa [jointChartLine] using ha j) i

def jointSupportedNonzeroDomain (S : Fin (n+1) → Fin (n+1) → Prop) : Set (JointSupportedChartParameter S) :=
  {p | (∀ i, p.1 i≠0) ∧ (∀ i, p.2.1 i≠0)}

theorem isOpen_jointSupportedNonzeroDomain (S : Fin (n+1) → Fin (n+1) → Prop) :
    IsOpen (jointSupportedNonzeroDomain S) := by
  have h : jointSupportedNonzeroDomain S=
      {p : JointSupportedChartParameter S | (∏ i, p.1 i*p.2.1 i)≠0} := by
    ext p
    simp only [jointSupportedNonzeroDomain,Set.mem_ofPred_eq,Finset.prod_ne_zero_iff,Finset.mem_univ,
      forall_true_left,mul_ne_zero_iff,forall_and]
  rw [h]
  exact isOpen_ne_fun (by fun_prop) continuous_const

noncomputable def jointSupportedEigenpairChart (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (p : JointSupportedChartParameter S) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  jointPathConstraintChartRaw (jointChartLine p.1) (jointChartLine p.2.1)
    (jointOffPivotExtension S p.2.2.2)+p.2.2.1 • 1

theorem jointSupportedEigenpairChart_support (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (p : JointSupportedChartParameter S)
    {i j : Fin (n+1)} (h : ¬S i j) :
    jointSupportedEigenpairChart S p i j=0 := by
  have hP : ¬JointScalarPivot i j := mt (hS i j) h
  have hD : i≠j := fun he ↦ hP (Or.inl he)
  have hF : i.val+1≠j.val := fun he ↦ hP (Or.inr he)
  unfold jointSupportedEigenpairChart jointPathConstraintChartRaw
  simp [jointOffPivotExtension,jointPathPivotMatrix,h,hD,hF]

theorem jointSupportedEigenpairChart_offPivot (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (p : JointSupportedChartParameter S) (q : JointOffPivotEntry S) :
    jointSupportedEigenpairChart S p q.val.1 q.val.2=p.2.2.2 q := by
  have hD : q.val.1≠q.val.2 := fun he ↦ q.property.2 (Or.inl he)
  have hF : q.val.1.val+1≠q.val.2.val := fun he ↦ q.property.2 (Or.inr he)
  unfold jointSupportedEigenpairChart jointPathConstraintChartRaw
  simp [jointOffPivotExtension,jointPathPivotMatrix,q.property,hD,hF]

theorem jointSupportedEigenpairChart_eigenlines (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    {p : JointSupportedChartParameter S} (hp : p∈jointSupportedNonzeroDomain S) :
    let Y := jointSupportedEigenpairChart S p-p.2.2.1 • 1
    Y*ᵥ jointChartLine p.2.1=0 ∧ jointChartLine p.1 ᵥ*Y=0 := by
  unfold jointSupportedEigenpairChart
  rw [add_sub_cancel_right,jointPathConstraintChartRaw_eq _ _
    (jointChartLine_nonzero hp.1) (jointChartLine_nonzero hp.2)]
  exact jointPathConstraintChart_eigenlines _ _ _ _ _

theorem differentiableAt_jointSupportedEigenpairChart (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    {p : JointSupportedChartParameter S} (hp : p∈jointSupportedNonzeroDomain S) :
    DifferentiableAt ℂ (jointSupportedEigenpairChart S) p := by
  let T (x : JointSupportedChartParameter S) : JointPathChartParameter n :=
    (jointChartLine x.1,jointChartLine x.2.1,jointOffPivotExtension S x.2.2.2)
  have hLine : Differentiable ℂ (jointChartLine (n:=n)) := by
    intro v
    apply differentiableAt_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [jointChartLine,Fin.snoc_last] using
        (differentiableAt_const (c := (1:ℂ)) (x := v))
    · simpa only [jointChartLine,Fin.snoc_castSucc] using
        (differentiableAt_apply (𝕜 := ℂ) j v)
  have hB : Differentiable ℂ (jointOffPivotExtension S) := by
    intro b
    change DifferentiableAt ℂ (fun x i j ↦ jointOffPivotExtension S x i j) b
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    unfold jointOffPivotExtension
    simp only [Matrix.of_apply]
    split
    · exact differentiableAt_apply (𝕜 := ℂ) _ b
    · exact differentiableAt_const _
  have hT : DifferentiableAt ℂ T p := by
    unfold T
    exact ((hLine.differentiableAt.comp p (by fun_prop)).prodMk
      ((hLine.differentiableAt.comp p (by fun_prop)).prodMk (hB.differentiableAt.comp p (by fun_prop))))
  have hN : T p∈jointPathChartNonzeroDomain n :=
    ⟨jointChartLine_nonzero hp.1,jointChartLine_nonzero hp.2⟩
  unfold jointSupportedEigenpairChart
  exact ((differentiableAt_jointPathConstraintChartRaw hN).comp p hT).add (by fun_prop)


theorem jointSupportedEigenpairChart_recovers (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hA : ∀ i j, ¬S i j → A i j=0)
    (l r : Fin n → ℂ) (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0) (z : ℂ)
    (hR : (A-z • 1)*ᵥ jointChartLine r=0) (hL : jointChartLine l ᵥ*(A-z • 1)=0) :
    jointSupportedEigenpairChart S (l,r,z,fun q ↦ A q.val.1 q.val.2)=A := by
  let Y := A-z • 1
  let H := jointOffPivotExtension S (fun q ↦ A q.val.1 q.val.2)
  let P : JointPathPivotCoordinates ℂ n := (fun i ↦ Y i i,fun j ↦ Y j.castSucc j.succ)
  have hY : Y=H+jointPathPivotMatrix P := by
    ext i j
    have hBase : (H+jointPathPivotMatrix P) i j=H i j+jointPathPivotMatrix P i j := rfl
    rw [hBase]
    by_cases hd : i=j
    · subst j
      have hp : JointScalarPivot i i := Or.inl rfl
      simp [H,jointOffPivotExtension,hp,jointPathPivotMatrix,P]
    · have he : Y i j=A i j := by
        simp [Y,Matrix.one_apply,hd]
      by_cases hF : i.val+1=j.val
      · have hp : JointScalarPivot i j := Or.inr hF
        let e : Fin n := ⟨i.val,by have := j.isLt; omega⟩
        have he₁ : e.castSucc=i := Fin.ext rfl
        have he₂ : e.succ=j := Fin.ext hF
        simp only [H,jointOffPivotExtension,Matrix.of_apply,hp,not_true_eq_false,and_false,dite_false,
          zero_add,jointPathPivotMatrix,ite_eq_right hd,dite_eq_left hF,P]
        change Y i j=Y e.castSucc e.succ
        rw [he₁,he₂]
      · have hp : ¬JointScalarPivot i j := fun hh ↦ hh.elim hd hF
        have hP : jointPathPivotMatrix P i j=0 := by simp [jointPathPivotMatrix,hd,hF]
        rw [hP,add_zero,he]
        by_cases hs : S i j
        · simp [H,jointOffPivotExtension,hs,hp]
        · simp [H,jointOffPivotExtension,hs,hA i j hs]
  have hL₀ := jointChartLine_nonzero hl
  have hR₀ := jointChartLine_nonzero hr
  have hConstr : jointPathReducedAction (jointChartLine l) (jointChartLine r) (H+jointPathPivotMatrix P)=0 := by
    rw [← hY]
    exact (jointPathReducedAction_zero_iff _ _ (hR₀ _) _).mpr ⟨hR,hL⟩
  change jointPathConstraintChartRaw (jointChartLine l) (jointChartLine r) H+z • 1=A
  rw [jointPathConstraintChartRaw_eq _ _ hL₀ hR₀,
    jointPathConstraintChart_recovers _ _ hL₀ hR₀ _ _ hConstr,← hY]
  exact sub_add_cancel _ _

end NHBandPoisson
