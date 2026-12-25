module

public import NHBandPoisson.HermitianMatrixCoordinates

/-! The pivot, first upper row and trailing Hermitian coordinates split Lebesgue measure. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory MeasureTheory.Measure

namespace NHBandPoisson

def hermitianFirstUpperEntry {n : ℕ} (i : Fin n) : FlagLowerEntry (n+1) :=
  ⟨0,i.succ,by change 0 < i.val + 1; omega⟩

def hermitianTrailingUpperEntry {n : ℕ} (a : FlagLowerEntry n) : FlagLowerEntry (n+1) :=
  ⟨a.1.succ,a.2.val.succ,Fin.succ_lt_succ_iff.mpr a.2.property⟩

def hermitianUpperEntrySplit (n : ℕ) : Fin n ⊕ FlagLowerEntry n ≃ FlagLowerEntry (n+1) :=
  Equiv.ofBijective (Sum.elim hermitianFirstUpperEntry hermitianTrailingUpperEntry) (by
    constructor
    · intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          exact congrArg Sum.inl (Fin.succ_inj.mp (congrArg (fun a : FlagLowerEntry (n+1) ↦ a.2.val) h))
        | inr j =>
          exact (Fin.succ_ne_zero j.1 (congrArg Sigma.fst h).symm).elim
      | inr i =>
        cases b with
        | inl j =>
          exact (Fin.succ_ne_zero i.1 (congrArg Sigma.fst h)).elim
        | inr j =>
          obtain ⟨a,b⟩ := i
          obtain ⟨c,d⟩ := j
          have h₀ : a = c := Fin.succ_inj.mp (congrArg Sigma.fst h)
          subst c
          have h₁ : b.val = d.val :=
            Fin.succ_inj.mp (congrArg (fun t : FlagLowerEntry (n+1) ↦ t.2.val) h)
          have hh : b = d := Subtype.ext h₁
          cases hh
          rfl
    · rintro ⟨i,j,hj⟩
      have hJ : j ≠ 0 := ne_of_gt (Fin.zero_le i |>.trans_lt hj)
      by_cases hi : i = 0
      · subst i
        refine ⟨Sum.inl (j.pred hJ),Sigma.ext rfl ?_⟩
        exact heq_of_eq (Subtype.ext (Fin.succ_pred j hJ))
      · have hlt : i.pred hi < j.pred hJ := by
          apply Fin.succ_lt_succ_iff.mp
          rw [Fin.succ_pred,Fin.succ_pred]
          exact hj
        refine ⟨Sum.inr ⟨i.pred hi,j.pred hJ,hlt⟩,?_⟩
        change hermitianTrailingUpperEntry ⟨i.pred hi,j.pred hJ,hlt⟩ = ⟨i,j,hj⟩
        have hPair {a b : Fin (n+1)} (ha : a = b)
            (x : {j // a < j}) (y : {j // b < j}) (hb : x.val = y.val) :
            (⟨a,x⟩ : FlagLowerEntry (n+1)) = ⟨b,y⟩ := by
          subst b
          exact congrArg (Sigma.mk a) (Subtype.ext hb)
        exact hPair (Fin.succ_pred i hi) _ _ (Fin.succ_pred j hJ))

def hermitianMatrixCoordinateSplit (n : ℕ)
    (x : HermitianMatrixCoordinates (n+1)) :
    ℝ × ((Fin n → ℂ) × HermitianMatrixCoordinates n) :=
  (x.1 0,((fun i ↦ x.2 (hermitianFirstUpperEntry i)),
    ((fun i ↦ x.1 i.succ),fun j ↦ x.2 (hermitianTrailingUpperEntry j))))

theorem exists_hermitianMatrixCoordinateSplitEquiv (n : ℕ) :
    ∃ e : HermitianMatrixCoordinates (n+1) ≃ᵐ ℝ × ((Fin n → ℂ) × HermitianMatrixCoordinates n),
      (e : _ → _) = hermitianMatrixCoordinateSplit n ∧ MeasurePreserving e volume volume := by
  let A := Fin n → ℝ
  let B := Fin n → ℂ
  let C := FlagLowerEntry n → ℂ
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
  let e := hermitianUpperEntrySplit n
  let U := MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ FlagLowerEntry n ↦ ℂ) e.symm
  let V := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ FlagLowerEntry n ↦ ℂ)
  have h₁ : MeasurePreserving E volume volume := volume_preserving_piFinSuccAbove _ 0
  have h₂ : MeasurePreserving U volume volume := volume_measurePreserving_piCongrLeft _ e.symm
  have h₃ : MeasurePreserving V volume volume := volume_measurePreserving_sumPiEquivProdPi _
  let P : (ℝ × A) × (B × C) ≃ᵐ ℝ × A × (B × C) := MeasurableEquiv.prodAssoc
  let J₁ : (A × B) × C ≃ᵐ A × B × C := MeasurableEquiv.prodAssoc
  let J₂ : (B × A) × C ≃ᵐ B × A × C := MeasurableEquiv.prodAssoc
  let S : A × B ≃ᵐ B × A := MeasurableEquiv.prodComm
  let T : A × B × C ≃ᵐ B × A × C :=
    (J₁.symm.trans (S.prodCongr (MeasurableEquiv.refl C))).trans J₂
  let F := ((E.prodCongr (U.trans V)).trans P).trans ((MeasurableEquiv.refl ℝ).prodCongr T)
  have hP : MeasurePreserving P volume volume := volume_preserving_prodAssoc
  have I₁ : MeasurePreserving J₁ volume volume := volume_preserving_prodAssoc
  have I₂ : MeasurePreserving J₂ volume volume := volume_preserving_prodAssoc
  have hS := measurePreserving_swap (μ := (volume : Measure A)) (ν := (volume : Measure B))
  have hSwap : MeasurePreserving T volume volume :=
    I₂.comp ((hS.prod (MeasurePreserving.id (volume : Measure C))).comp (I₁.symm _))
  have hp : MeasurePreserving F volume volume :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod hSwap).comp
      (hP.comp (h₁.prod (h₃.comp h₂)))
  have hEq : (fun x : HermitianMatrixCoordinates (n+1) ↦
        ((E x.1).1, ((V (U x.2)).1, ((E x.1).2, (V (U x.2)).2)))) =
      hermitianMatrixCoordinateSplit n := by
    funext x
    apply Prod.ext
    · rfl
    apply Prod.ext
    · funext j
      exact piCongrLeft_complex_apply e x.2 (Sum.inl j)
    · apply Prod.ext
      · funext j
        change x.1 ((0 : Fin (n+1)).succAbove j) = x.1 j.succ
        rw [Fin.succAbove_zero]
      · funext j
        exact piCongrLeft_complex_apply e x.2 (Sum.inr j)
  exact ⟨F,hEq,hp⟩

def hermitianMatrixCoordinateSplitEquiv (n : ℕ) :
    HermitianMatrixCoordinates (n+1) ≃ᵐ ℝ × ((Fin n → ℂ) × HermitianMatrixCoordinates n) :=
  (exists_hermitianMatrixCoordinateSplitEquiv n).choose

theorem hermitianMatrixCoordinateSplitEquiv_apply (n : ℕ) (x : HermitianMatrixCoordinates (n+1)) :
    hermitianMatrixCoordinateSplitEquiv n x = hermitianMatrixCoordinateSplit n x :=
  congrFun (exists_hermitianMatrixCoordinateSplitEquiv n).choose_spec.1 x

theorem volume_preserving_hermitianMatrixCoordinateSplitEquiv (n : ℕ) :
    MeasurePreserving (hermitianMatrixCoordinateSplitEquiv n) volume volume :=
  (exists_hermitianMatrixCoordinateSplitEquiv n).choose_spec.2

theorem volume_preserving_hermitianMatrixCoordinateSplit (n : ℕ) :
    MeasurePreserving (hermitianMatrixCoordinateSplit n) volume volume := by
  have h : (hermitianMatrixCoordinateSplitEquiv n : _ → _) = hermitianMatrixCoordinateSplit n :=
    funext (hermitianMatrixCoordinateSplitEquiv_apply n)
  rw [← h]
  exact volume_preserving_hermitianMatrixCoordinateSplitEquiv n

end NHBandPoisson
