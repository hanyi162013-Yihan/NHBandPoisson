module

public import NHBandPoisson.PartitionDecoupledMatrix

/-! Cutting the sampled ring splits each principal collar into its two
original halves. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson.OpenPathPartition

variable {W ℓ m h : ℕ}

private theorem exists_leaf_at_end (P : OpenPathPartition ℓ) :
    ∃ i : P.Leaf,P.leafStart i+P.leafLength i=ℓ := by
  induction P with
  | single L =>
    exact ⟨(),Nat.zero_add _⟩
  | @split L M Q ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨Sum.inr j,?_⟩
    change (L+Q.leafStart j)+Q.leafLength j=L+M
    omega

private theorem exists_leaf_ending_at_start (P : OpenPathPartition ℓ) (i : P.Leaf)
    (hi : 0<P.leafStart i) :
    ∃ j : P.Leaf,P.leafStart j+P.leafLength j=P.leafStart i := by
  induction P with
  | single L =>
    change 0<0 at hi
    omega
  | @split L M Q ih =>
    change Unit ⊕ Q.Leaf at i
    rcases i with _ | i
    · change 0<0 at hi
      omega
    · by_cases h : Q.leafStart i=0
      · refine ⟨Sum.inl (),?_⟩
        change 0+L=L+Q.leafStart i
        omega
      · obtain ⟨j,hj⟩ := ih i (Nat.pos_of_ne_zero h)
        refine ⟨Sum.inr j,?_⟩
        change (L+Q.leafStart j)+Q.leafLength j=L+Q.leafStart i
        omega

private theorem exists_collar_predecessor (P : OpenPathPartition ℓ) (i : P.Leaf) :
    ∃ j : P.Leaf,P.leafStart j+P.leafLength j=(if P.leafStart i=0 then ℓ else P.leafStart i) := by
  by_cases hi : P.leafStart i=0
  · simpa only [ite_eq_left hi] using exists_leaf_at_end P
  · simpa only [ite_eq_right hi] using exists_leaf_ending_at_start P i (Nat.pos_of_ne_zero hi)

private theorem collarRightHalf_block_val (P : OpenPathPartition (m+3))
    (hMin : P.minimumLength (2*h+2*h+1)) (hr : 2*h+2*h<m+3)
    (i : P.Leaf) (x : Site W (2*h)) :
    ((ringArcSiteEmbedding W (P.collarRightStart i) (by omega : 2*h≤m+3)) x).1.val=
      P.leafStart i+x.1.val := by
  let U : Fin (m+3) := ⟨0+x.1.val,by have := x.1.isLt; omega⟩
  have hL := P.leafLength_ge_of_minimumLength hMin i
  have hB := P.leafStart_add_leafLength_le i
  have hx := x.1.isLt
  change (U+P.collarRightStart i).val=_
  rw [Fin.val_add]
  change ((0+x.1.val)+P.leafStart i%(m+3))%(m+3)=_
  rw [zero_add,Nat.add_mod_mod,Nat.add_comm x.1.val,Nat.mod_eq_of_lt (by omega)]

private theorem collarLeftHalf_block_val (P : OpenPathPartition (m+3))
    (hMin : P.minimumLength (2*h+2*h+1)) (hr : 2*h+2*h<m+3) (hh : 0<h)
    (i j : P.Leaf) (hj : P.leafStart j+P.leafLength j=
      (if P.leafStart i=0 then m+3 else P.leafStart i)) (x : Site W (2*h)) :
    ((ringArcSiteEmbedding W (P.collarLeftStart h i) (by omega : 2*h≤m+3)) x).1.val=
      P.leafStart j+P.leafLength j-2*h+x.1.val := by
  let N := m+3
  let E := P.leafStart j+P.leafLength j
  let s := P.leafStart i
  let U : Fin N := ⟨0+x.1.val,by have := x.1.isLt; omega⟩
  have hE₀ : 2*h≤E := by
    have h := P.leafLength_ge_of_minimumLength hMin j
    unfold E
    omega
  have hE₁ : E≤N := P.leafStart_add_leafLength_le j
  have hx := x.1.isLt
  have hs : (P.collarLeftStart h i).val=E-2*h := by
    change (N+s-2*h)%N=E-2*h
    change E=(if s=0 then N else s) at hj
    by_cases hs0 : s=0
    · rw [ite_eq_left hs0] at hj
      rw [hs0,add_zero,← hj,Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right hs0] at hj
      rw [← hj,show N+E-2*h=(E-2*h)+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  change (U+P.collarLeftStart h i).val=E-2*h+x.1.val
  rw [Fin.val_add,hs]
  change (0+x.1.val+(E-2*h))%N=E-2*h+x.1.val
  rw [zero_add,Nat.mod_eq_of_lt (by omega),add_comm]

private theorem cutPeriodicWrap_eq_on_short_interval (A : BandMatrix W ℓ)
    (hA : ∀ u v,¬Adjacent u.1 v.1 → A u v=0)
    {s k : ℕ} (hk : k+1<ℓ) {u v : Site W ℓ}
    (hu : s≤u.1.val ∧ u.1.val<s+k) (hv : s≤v.1.val ∧ v.1.val<s+k) :
    cutPeriodicWrap A u v=A u v := by
  by_cases hOpen : OpenAdjacent u.1 v.1
  · simp [cutPeriodicWrap,hOpen]
  have hAdj : ¬Adjacent u.1 v.1 := by
    intro hAdj
    apply hOpen
    rcases hAdj with h | h | h
    · exact Or.inl h
    · have hN : u.1.val+1<ℓ := by
        by_contra! hn
        have hEq : u.1.val+1=ℓ := by have := u.1.isLt; omega
        rw [hEq,Nat.mod_self] at h
        omega
      rw [Nat.mod_eq_of_lt hN] at h
      exact Or.inr (Or.inl h)
    · have hN : v.1.val+1<ℓ := by
        by_contra! hn
        have hEq : v.1.val+1=ℓ := by have := v.1.isLt; omega
        rw [hEq,Nat.mod_self] at h
        omega
      rw [Nat.mod_eq_of_lt hN] at h
      exact Or.inr (Or.inr h)
  simp [cutPeriodicWrap,hOpen,hA _ _ hAdj]

private def collarHalfEquiv (W h : ℕ) :
    Site W (2*h) ⊕ Site W (2*h) ≃ Site W (2*h+2*h) :=
  (Equiv.sumProdDistrib (Fin (2*h)) (Fin (2*h)) (Fin W)).symm.trans
    (finSumFinEquiv.prodCongr (Equiv.refl (Fin W)))

private theorem collarHalfEquiv_inl (x : Site W (2*h)) :
    collarHalfEquiv W h (Sum.inl x)=pathSplitLeftEmbedding W (2*h) (2*h) x := by
  apply Prod.ext
  · apply Fin.ext
    change x.1.val=0+x.1.val
    omega
  · rfl

private theorem collarHalfEquiv_inr (x : Site W (2*h)) :
    collarHalfEquiv W h (Sum.inr x)=pathSplitRightEmbedding W (2*h) (2*h) x := by
  rfl

theorem collarArc_leftHalf_comp (P : OpenPathPartition (m+3)) (hr : 2*h+2*h<m+3) (i : P.Leaf) :
    (pathSplitLeftEmbedding W (2*h) (2*h)).trans
      (ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le)=
      ringArcSiteEmbedding W (P.collarLeftStart h i) (by omega : 2*h≤m+3) := by
  apply Function.Embedding.ext
  intro x
  apply Prod.ext
  · let s := P.collarLeftStart h i
    let f : Fin (m+3) := ⟨0+x.1.val,by have := x.1.isLt; omega⟩
    let g : Fin (m+3) := ⟨0+((pathSplitLeftEmbedding W (2*h) (2*h)) x).1.val,
      by have := ((pathSplitLeftEmbedding W (2*h) (2*h)) x).1.isLt; omega⟩
    change g+s=f+s
    congr 1
    apply Fin.ext
    change 0+((pathSplitLeftEmbedding W (2*h) (2*h)) x).1.val=0+x.1.val
    rw [pathSplitLeftEmbedding_block_val,zero_add]
  · rfl

theorem collarArc_rightHalf_comp (P : OpenPathPartition (m+3)) (hr : 2*h+2*h<m+3) (i : P.Leaf) :
    (pathSplitRightEmbedding W (2*h) (2*h)).trans
      (ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le)=
      ringArcSiteEmbedding W (P.collarRightStart i) (by omega : 2*h≤m+3) := by
  apply Function.Embedding.ext
  intro x
  let s := P.collarLeftStart h i
  let c := Fin.ofNat (m+3) (2*h)
  let f : Fin (m+3) := ⟨0+x.1.val,by have := x.1.isLt; omega⟩
  let g : Fin (m+3) := ⟨0+((pathSplitRightEmbedding W (2*h) (2*h)) x).1.val,
    by have := ((pathSplitRightEmbedding W (2*h) (2*h)) x).1.isLt; omega⟩
  have hg : g=f+c := by
    apply Fin.ext
    rw [Fin.val_add]
    change 0+(2*h+x.1.val)=((0+x.1.val)+((2*h)%(m+3)))%(m+3)
    rw [zero_add,zero_add,Nat.add_mod_mod,Nat.mod_eq_of_lt (by have := x.1.isLt; omega),add_comm]
  apply Prod.ext
  · change g+s=f+P.collarRightStart i
    rw [hg,add_assoc,add_comm c s,collarLeftStart_add_eq_rightStart P hr]
  · rfl

set_option maxHeartbeats 1200000 in
private theorem collarArcCount_decoupled_eq_halves (P : OpenPathPartition (m+3))
    (hMin : P.minimumLength (2*h+2*h+1)) (hr : 2*h+2*h<m+3) (hh : 0<h)
    (A : BandMatrix W (m+3)) (hA : ∀ u v,¬Adjacent u.1 v.1 → A u v=0)
    (i : P.Leaf) (S : Set ℂ) :
    let Y := P.decoupledMatrix (cutPeriodicWrap A)
    let E := ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le
    let hs : 2*h≤m+3 := by omega
    let L := ringArcSiteEmbedding W (P.collarLeftStart h i) hs
    let R := ringArcSiteEmbedding W (P.collarRightStart i) hs
    eigenvalueCountIn (Y.submatrix E E) S=
      eigenvalueCountIn (A.submatrix L L) S+eigenvalueCountIn (A.submatrix R R) S := by
  intro Y E hs L R
  obtain ⟨j,hj⟩ := exists_collar_predecessor P i
  let t := P.leafStart j+P.leafLength j-2*h
  let s := P.leafStart i
  have hLenI := P.leafLength_ge_of_minimumLength hMin i
  have hLenJ := P.leafLength_ge_of_minimumLength hMin j
  have hLeft (x : Site W (2*h)) : (L x).1.val=t+x.1.val :=
    collarLeftHalf_block_val P hMin hr hh i j hj x
  have hRight (x : Site W (2*h)) : (R x).1.val=s+x.1.val :=
    collarRightHalf_block_val P hMin hr i x
  have hIdxL (x : Site W (2*h)) : P.leafIndex (L x)=j := by
    have hv := hLeft x
    have hx := x.1.isLt
    apply P.leafIndex_eq_of_block_mem j (L x) <;> unfold t at hv <;> omega
  have hIdxR (x : Site W (2*h)) : P.leafIndex (R x)=i := by
    have hv := hRight x
    have hx := x.1.isLt
    apply P.leafIndex_eq_of_block_mem i (R x) <;> unfold s at hv <;> omega
  have hL (x y : Site W (2*h)) : Y (L x) (L y)=A (L x) (L y) := by
    unfold Y
    rw [P.decoupledMatrix_apply_same_leaf _ ((hIdxL x).trans (hIdxL y).symm)]
    apply cutPeriodicWrap_eq_on_short_interval A hA (s:=t) (k:=2*h) (by omega)
    · have hv := hLeft x
      have hx := x.1.isLt
      omega
    · have hv := hLeft y
      have hy := y.1.isLt
      omega
  have hR (x y : Site W (2*h)) : Y (R x) (R y)=A (R x) (R y) := by
    unfold Y
    rw [P.decoupledMatrix_apply_same_leaf _ ((hIdxR x).trans (hIdxR y).symm)]
    apply cutPeriodicWrap_eq_on_short_interval A hA (s:=s) (k:=2*h) (by omega)
    · have hv := hRight x
      have hx := x.1.isLt
      omega
    · have hv := hRight y
      have hy := y.1.isLt
      omega
  have hCross (x y : Site W (2*h)) : Y (L x) (R y)=0 ∧ Y (R y) (L x)=0 := by
    by_cases h : s=0
    · change P.leafStart j+P.leafLength j=(if s=0 then m+3 else s) at hj
      rw [ite_eq_left h] at hj
      have hl := hLeft x
      have hr' := hRight y
      have hx := x.1.isLt
      have hy := y.1.isLt
      unfold t at hl
      have hGap : (R y).1.val+1<(L x).1.val := by omega
      have hOff : ¬OpenAdjacent (L x).1 (R y).1 := by
        intro hAdj
        rcases hAdj with hEq | hEq | hEq
        · have hv := congrArg Fin.val hEq
          omega
        · omega
        · omega
      have hOff' : ¬OpenAdjacent (R y).1 (L x).1 := fun h' ↦ hOff (openAdjacent_comm.mp h')
      exact ⟨P.decoupledMatrix_zero_of_zero _ (by simp [cutPeriodicWrap,hOff]),
        P.decoupledMatrix_zero_of_zero _ (by simp [cutPeriodicWrap,hOff'])⟩
    · have hji : j≠i := by
        intro he
        subst j
        change P.leafStart i+P.leafLength i=(if s=0 then m+3 else s) at hj
        rw [ite_eq_right h] at hj
        unfold s at hj
        omega
      have hLR : P.leafIndex (L x)≠P.leafIndex (R y) := by rwa [hIdxL,hIdxR]
      exact ⟨P.decoupledMatrix_apply_distinct_leaf _ hLR,P.decoupledMatrix_apply_distinct_leaf _ hLR.symm⟩
  let e := collarHalfEquiv W h
  have heL (x : Site W (2*h)) : E (e (.inl x))=L x := by
    change E (collarHalfEquiv W h (.inl x))=L x
    rw [collarHalfEquiv_inl]
    exact congrArg (fun f : Site W (2*h) ↪ Site W (m+3) ↦ f x) (P.collarArc_leftHalf_comp hr i)
  have heR (x : Site W (2*h)) : E (e (.inr x))=R x := by
    change E (collarHalfEquiv W h (.inr x))=R x
    rw [collarHalfEquiv_inr]
    exact congrArg (fun f : Site W (2*h) ↪ Site W (m+3) ↦ f x) (P.collarArc_rightHalf_comp hr i)
  have hBlocks : (Y.submatrix E E).submatrix e e=Matrix.fromBlocks (A.submatrix L L) 0 0 (A.submatrix R R) := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with x | x <;> rcases y with y | y
    · simpa only [Matrix.submatrix_apply,Matrix.fromBlocks_apply₁₁,heL] using hL x y
    · simpa only [Matrix.submatrix_apply,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,heL,heR] using (hCross x y).1
    · simpa only [Matrix.submatrix_apply,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply,heL,heR] using (hCross y x).2
    · simpa only [Matrix.submatrix_apply,Matrix.fromBlocks_apply₂₂,heR] using hR x y
  rw [← matrixEigenvalueCount_band,← matrixEigenvalueCount_submatrix_equiv _ e,hBlocks,
    matrixEigenvalueCount_fromBlocks_zero,matrixEigenvalueCount_band,matrixEigenvalueCount_band]

theorem splitCollarPrincipalCount_eq_sum (P : OpenPathPartition (m+3))
    (hMin : P.minimumLength (2*h+2*h+1)) (hr : 2*h+2*h<m+3) (hh : 0<h)
    (A : BandMatrix W (m+3)) (hA : ∀ u v,¬Adjacent u.1 v.1 → A u v=0) (S : Set ℂ) :
    P.collarPrincipalCount hMin hr (P.decoupledMatrix (cutPeriodicWrap A)) S=
      P.splitCollarEigenvalueCount hr A S := by
  have hY (u v : Site W (m+3)) (h : ¬Adjacent u.1 v.1) :
      P.decoupledMatrix (cutPeriodicWrap A) u v=0 := by
    apply P.decoupledMatrix_zero_of_zero
    simp [cutPeriodicWrap,hA u v h]
  rw [P.collarPrincipalCount_eq_sum hMin hr _ hY]
  unfold collarEigenvalueCount splitCollarEigenvalueCount
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact collarArcCount_decoupled_eq_halves P hMin hr hh A hA i S

end NHBandPoisson.OpenPathPartition
