module

public import NHBandPoisson.PartitionCollarActualCounts
public import NHBandPoisson.BlockDiagonalSpectralCount

/-! The collar arcs form the principal collar submatrix in Lemma 4.4. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators Fin.NatCast

namespace NHBandPoisson.OpenPathPartition

variable {W m h : ℕ}

theorem collarLeftStart_add_eq_rightStart (P : OpenPathPartition (m+3))
    (hr : 2*h+2*h<m+3) (i : P.Leaf) :
    P.collarLeftStart h i+Fin.ofNat (m+3) (2*h)=P.collarRightStart i := by
  let n := m+3
  let s := P.leafStart i
  apply Fin.ext
  rw [Fin.val_add]
  change (((n+s-2*h)%n)+((2*h)%n))%n=s%n
  rw [Nat.mod_add_mod,Nat.add_mod_mod,show n+s-2*h+2*h=n+s by omega]
  rw [Nat.add_comm n s,Nat.add_mod_right]

private theorem collar_rotated_block_val (P : OpenPathPartition (m+3))
    (hMin : P.minimumLength (2*h+2*h+1)) (hr : 2*h+2*h<m+3)
    (i : P.Leaf) (x : Site W (2*h+2*h)) :
    (((ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le) x).1+
      Fin.ofNat (m+3) (2*h)).val=P.leafStart i+x.1.val := by
  let n := m+3
  let s := P.leafStart i
  let u : Fin n := ⟨0+x.1.val,by have := x.1.isLt; omega⟩
  let k := Fin.ofNat n (2*h)
  have hB := P.leafStart_add_leafLength_le i
  have hL := P.leafLength_ge_of_minimumLength hMin i
  have hx := x.1.isLt
  have hLess : s+x.1.val<n := by unfold s n; omega
  have hStart : P.collarLeftStart h i+k=P.collarRightStart i :=
    collarLeftStart_add_eq_rightStart P hr i
  change ((u+P.collarLeftStart h i)+k).val=s+x.1.val
  rw [add_assoc,hStart,Fin.val_add]
  change ((0+x.1.val)+(s%n))%n=s+x.1.val
  rw [zero_add,Nat.add_mod_mod,Nat.add_comm _ s,Nat.mod_eq_of_lt hLess]

theorem not_adjacent_distinct_collar_arcs (P : OpenPathPartition (m+3))
    (hMin : P.minimumLength (2*h+2*h+1)) (hr : 2*h+2*h<m+3)
    {i j : P.Leaf} (hij : i≠j) (x y : Site W (2*h+2*h)) :
    ¬Adjacent ((ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le) x).1
      ((ringArcSiteEmbedding W (P.collarLeftStart h j) hr.le) y).1 := by
  let n := m+3
  let k := Fin.ofNat n (2*h)
  let a := ((ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le) x).1+k
  let b := ((ringArcSiteEmbedding W (P.collarLeftStart h j) hr.le) y).1+k
  have ha : a.val=P.leafStart i+x.1.val := collar_rotated_block_val P hMin hr i x
  have hb : b.val=P.leafStart j+y.1.val := collar_rotated_block_val P hMin hr j y
  have hxi := x.1.isLt
  have hyj := y.1.isLt
  have hi := P.leafLength_ge_of_minimumLength hMin i
  have hj := P.leafLength_ge_of_minimumLength hMin j
  have hI := P.leafStart_add_leafLength_le i
  have hJ := P.leafStart_add_leafLength_le j
  have hSep := P.disjoint_leafIntervals hij
  have hA : a.val+1<n := by unfold n; omega
  have hB : b.val+1<n := by unfold n; omega
  intro h
  have h' : Adjacent a b := (adjacent_rotate_iff k _ _).mpr h
  unfold Adjacent at h'
  rcases h' with h' | h' | h'
  · have hv := congrArg Fin.val h'
    omega
  · rw [Nat.mod_eq_of_lt hA] at h'
    omega
  · rw [Nat.mod_eq_of_lt hB] at h'
    omega

/-- The union of the collars is indexed by a disjoint family of cyclic arcs. -/
def collarUnionEmbedding (P : OpenPathPartition (m+3))
    (hMin : P.minimumLength (2*h+2*h+1)) (hr : 2*h+2*h<m+3) :
    (Σ _ : P.Leaf,Site W (2*h+2*h)) ↪ Site W (m+3) where
  toFun p := (ringArcSiteEmbedding W (P.collarLeftStart h p.1) hr.le) p.2
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hp
    by_cases h : i=j
    · subst j
      exact congrArg (Sigma.mk i) ((ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le).injective hp)
    · exfalso
      apply not_adjacent_distinct_collar_arcs P hMin hr h x y
      exact Or.inl (congrArg Prod.fst hp)

noncomputable def collarPrincipalCount (P : OpenPathPartition (m+3))
    (hMin : P.minimumLength (2*h+2*h+1)) (hr : 2*h+2*h<m+3)
    (A : BandMatrix W (m+3)) (S : Set ℂ) : ℕ := by
  classical
  let J := Set.range (P.collarUnionEmbedding (W:=W) hMin hr)
  letI : Fintype J := Fintype.ofFinite _
  exact matrixEigenvalueCount (A.submatrix (Subtype.val : J → Site W (m+3)) Subtype.val) S

/-- The sum over the collars is exactly the count in their principal union. -/
theorem collarPrincipalCount_eq_sum (P : OpenPathPartition (m+3))
    (hMin : P.minimumLength (2*h+2*h+1)) (hr : 2*h+2*h<m+3)
    (A : BandMatrix W (m+3)) (hA : ∀ u v,¬Adjacent u.1 v.1 → A u v=0) (S : Set ℂ) :
    P.collarPrincipalCount hMin hr A S=P.collarEigenvalueCount hr A S := by
  classical
  let E := P.collarUnionEmbedding (W:=W) hMin hr
  let J := Set.range E
  letI : Fintype J := Fintype.ofFinite _
  let f : (Σ _ : P.Leaf,Site W (2*h+2*h)) ≃ J := Equiv.ofInjective E E.injective
  let C (i : P.Leaf) := A.submatrix
    (ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le)
    (ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le)
  have hReindex : (A.submatrix (Subtype.val : J → Site W (m+3)) Subtype.val).submatrix f f=
      A.submatrix E E := rfl
  change matrixEigenvalueCount (A.submatrix (Subtype.val : J → Site W (m+3)) Subtype.val) S=_
  rw [← matrixEigenvalueCount_submatrix_equiv _ f,hReindex]
  have hD (i : P.Leaf) (x y : Site W (2*h+2*h)) :
      (A.submatrix E E) ⟨i,x⟩ ⟨i,y⟩=C i x y := rfl
  have hO {i j : P.Leaf} (hij : i≠j) (x y : Site W (2*h+2*h)) :
      (A.submatrix E E) ⟨i,x⟩ ⟨j,y⟩=0 :=
    hA _ _ (not_adjacent_distinct_collar_arcs P hMin hr hij x y)
  rw [matrixEigenvalueCount_eq_sum_of_sigmaBlocks _ C hD hO S]
  simp only [matrixEigenvalueCount_band]
  rfl

end NHBandPoisson.OpenPathPartition
