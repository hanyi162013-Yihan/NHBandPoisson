module

public import NHBandPoisson.HermitianMatrixCoordinateSplit

/-! The last diagonal, last upper column and leading Hermitian block split Lebesgue measure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure

namespace NHBandPoisson

def hermitianLastUpperEntry {n : ℕ} (i : Fin n) : FlagLowerEntry (n+1) :=
  ⟨i.castSucc,Fin.last n,Fin.castSucc_lt_last i⟩

def hermitianLeadingUpperEntry {n : ℕ} (p : FlagLowerEntry n) : FlagLowerEntry (n+1) :=
  ⟨p.1.castSucc,p.2.val.castSucc,Fin.castSucc_lt_castSucc_iff.mpr p.2.property⟩

private theorem flagLowerEntry_eq_of_indices {n : ℕ} {a b : FlagLowerEntry n}
    (ha : a.1=b.1) (hb : a.2.val=b.2.val) : a=b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨i',j'⟩ := b
  change i=i' at ha
  subst i'
  exact congrArg (Sigma.mk i) (Subtype.ext hb)

def hermitianLastUpperEntrySplit (n : ℕ) : Fin n ⊕ FlagLowerEntry n ≃ FlagLowerEntry (n+1) :=
  Equiv.ofBijective (Sum.elim hermitianLastUpperEntry hermitianLeadingUpperEntry) (by
    constructor
    · intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          exact congrArg Sum.inl (Fin.castSucc_inj.mp (congrArg Sigma.fst h))
        | inr p =>
          exact (Fin.castSucc_ne_last p.2.val (congrArg (fun a ↦ a.2.val) h).symm).elim
      | inr p =>
        cases b with
        | inl j =>
          exact (Fin.castSucc_ne_last p.2.val (congrArg (fun a ↦ a.2.val) h)).elim
        | inr q =>
          exact congrArg Sum.inr (flagLowerEntry_eq_of_indices
            (Fin.castSucc_inj.mp (congrArg Sigma.fst h))
            (Fin.castSucc_inj.mp (congrArg (fun a ↦ a.2.val) h)))
    · rintro ⟨i,j,h⟩
      have hi : i≠Fin.last n := ne_of_lt (h.trans_le (Fin.le_last j))
      obtain ⟨i',rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j',rfl⟩ | rfl
      · exact ⟨Sum.inr ⟨i',j',Fin.castSucc_lt_castSucc_iff.mp h⟩,rfl⟩
      · exact ⟨Sum.inl i',rfl⟩)

def hermitianLastCoordinateSplitEquiv (n : ℕ) :
    HermitianMatrixCoordinates (n+1) ≃ᵐ ℝ × ((Fin n → ℂ) × HermitianMatrixCoordinates n) :=
  let A := Fin n → ℝ
  let B := Fin n → ℂ
  let C := FlagLowerEntry n → ℂ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) (Fin.last n)
  let U := MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ FlagLowerEntry n ↦ ℂ)
    (hermitianLastUpperEntrySplit n).symm
  let V := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ FlagLowerEntry n ↦ ℂ)
  let S : A × B ≃ᵐ B × A := MeasurableEquiv.prodComm
  let P : (ℝ × A) × (B × C) ≃ᵐ ℝ × A × (B × C) := MeasurableEquiv.prodAssoc
  let J₁ : (A × B) × C ≃ᵐ A × B × C := MeasurableEquiv.prodAssoc
  let J₂ : (B × A) × C ≃ᵐ B × A × C := MeasurableEquiv.prodAssoc
  let T := (J₁.symm.trans (S.prodCongr (MeasurableEquiv.refl C))).trans J₂
  ((e.prodCongr (U.trans V)).trans P).trans ((MeasurableEquiv.refl ℝ).prodCongr T)

theorem volume_preserving_hermitianLastCoordinateSplitEquiv (n : ℕ) :
    MeasurePreserving (hermitianLastCoordinateSplitEquiv n) volume volume := by
  let A := Fin n → ℝ
  let B := Fin n → ℂ
  let C := FlagLowerEntry n → ℂ
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) (Fin.last n)
  have h₂ := volume_measurePreserving_piCongrLeft
    (fun _ : Fin n ⊕ FlagLowerEntry n ↦ ℂ) (hermitianLastUpperEntrySplit n).symm
  have h₃ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ FlagLowerEntry n ↦ ℂ)
  have hP : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × A) × (B × C) ≃ᵐ ℝ × A × (B × C)) volume volume :=
    volume_preserving_prodAssoc
  have hJ₁ : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (A × B) × C ≃ᵐ A × B × C) volume volume :=
    volume_preserving_prodAssoc
  have hJ₂ : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (B × A) × C ≃ᵐ B × A × C) volume volume :=
    volume_preserving_prodAssoc
  have hS := measurePreserving_swap (μ := (volume : Measure A)) (ν := (volume : Measure B))
  have hT := hJ₂.comp ((hS.prod (MeasurePreserving.id (volume : Measure C))).comp (hJ₁.symm _))
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod hT).comp
    (hP.comp (h₁.prod (h₃.comp h₂)))

theorem hermitianLastCoordinateSplitEquiv_apply (n : ℕ)
    (x : HermitianMatrixCoordinates (n+1)) :
    hermitianLastCoordinateSplitEquiv n x =
      (x.1 (Fin.last n),((fun i ↦ x.2 (hermitianLastUpperEntry i)),
        ((fun i ↦ x.1 i.castSucc),fun p ↦ x.2 (hermitianLeadingUpperEntry p)))) := by
  unfold hermitianLastCoordinateSplitEquiv
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    exact piCongrLeft_complex_apply (hermitianLastUpperEntrySplit n) x.2 (.inl i)
  · apply Prod.ext
    · funext i
      change x.1 ((Fin.last n).succAbove i)=x.1 i.castSucc
      rw [Fin.succAbove_last]
    · funext p
      exact piCongrLeft_complex_apply (hermitianLastUpperEntrySplit n) x.2 (.inr p)

end NHBandPoisson
