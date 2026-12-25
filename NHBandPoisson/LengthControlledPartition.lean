module

public import NHBandPoisson.PathPartitionIntervals

/-! Partition a scalar block count into paths of comparable length. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson.OpenPathPartition

variable {ℓ : ℕ}

theorem card_leaf (P : OpenPathPartition ℓ) : Fintype.card P.Leaf=P.cutCount+1 := by
  induction P with
  | single L => simp [Leaf,cutCount]
  | split L P ih =>
    change Fintype.card (Unit ⊕ P.Leaf)=(P.cutCount+1)+1
    rw [Fintype.card_sum,Fintype.card_unit,ih]
    omega

theorem sum_leafLength (P : OpenPathPartition ℓ) : (∑ i, P.leafLength i)=ℓ := by
  induction P with
  | single L => simp [Leaf,leafLength]
  | @split L M P ih =>
    let e : (OpenPathPartition.split L P).Leaf ≃ Unit ⊕ P.Leaf := Equiv.refl _
    have h : (∑ j, (OpenPathPartition.split L P).leafLength j)=
        ∑ i : Unit ⊕ P.Leaf, Sum.elim (fun _ ↦ L) P.leafLength i := by
      calc
        _ = ∑ i : Unit ⊕ P.Leaf, (OpenPathPartition.split L P).leafLength (e.symm i) :=
          (e.symm.sum_comp (OpenPathPartition.split L P).leafLength).symm
        _ = _ := Finset.sum_congr rfl (fun j _ ↦ by cases j <;> rfl)
    rw [h,Fintype.sum_sum_type]
    simp [ih]

theorem cutCount_mul_le_of_minimumLength (P : OpenPathPartition ℓ) {h : ℕ}
    (hP : P.minimumLength h) : (P.cutCount+1)*h≤ℓ := by
  calc
    _ = ∑ _i : P.Leaf,h := by rw [Finset.sum_const,Finset.card_univ,card_leaf,nsmul_eq_mul]; rfl
    _ ≤ ∑ i : P.Leaf,P.leafLength i :=
      Finset.sum_le_sum (fun i _ ↦ leafLength_ge_of_minimumLength P hP i)
    _ = _ := sum_leafLength P

private theorem exists_lengthControlledPartition_transfer {L M k : ℕ} (h : L=M)
    (P : OpenPathPartition L) (hP : P.minimumLength k) (hMax : ∀ i : P.Leaf, P.leafLength i<2*k) :
    ∃ Q : OpenPathPartition M, Q.minimumLength k ∧ ∀ i : Q.Leaf, Q.leafLength i<2*k := by
  subst M
  exact ⟨P,hP,hMax⟩

/-- Every leaf has at least k blocks and fewer than 2k blocks. -/
theorem exists_lengthControlledPartition {k ℓ : ℕ} (hk : 0<k) (hℓ : k≤ℓ) :
    ∃ P : OpenPathPartition ℓ, P.minimumLength k ∧
      (∀ i : P.Leaf, P.leafLength i<2*k) ∧ (P.cutCount+1)*k≤ℓ := by
  have hExists (L : ℕ) (hL : k≤L) :
      ∃ P : OpenPathPartition L, P.minimumLength k ∧ ∀ i : P.Leaf, P.leafLength i<2*k := by
    induction L using Nat.strong_induction_on with
    | h L ih =>
      by_cases h : L<2*k
      · exact ⟨.single L,hL,fun _ ↦ h⟩
      have hRem : k≤L-k := by omega
      have hShort : L-k<L := by omega
      obtain ⟨Q,hQ,hMax⟩ := ih (L-k) hShort hRem
      refine exists_lengthControlledPartition_transfer (Nat.add_sub_of_le hL)
        (.split k Q) ⟨le_rfl,hQ⟩ ?_
      intro i
      change Unit ⊕ Q.Leaf at i
      rcases i with _ | i
      · change k<2*k
        omega
      · exact hMax i
  obtain ⟨P,hP,hMax⟩ := hExists ℓ hℓ
  exact ⟨P,hP,hMax,cutCount_mul_le_of_minimumLength P hP⟩

end NHBandPoisson.OpenPathPartition
