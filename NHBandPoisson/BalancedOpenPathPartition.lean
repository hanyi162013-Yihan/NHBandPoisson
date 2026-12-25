module

public import NHBandPoisson.PathPartitionIntervals

/-! Explicit consecutive partitions with asymptotically equal pieces. -/

@[expose] public section

namespace NHBandPoisson.OpenPathPartition

def pathRepeatLength (q r : ℕ) : ℕ→ℕ
  | 0 => q+r
  | k+1 => q+pathRepeatLength q r k

theorem pathRepeatLength_eq (q r k : ℕ) : pathRepeatLength q r k=(k+1)*q+r := by
  induction k with
  | zero => simp [pathRepeatLength]
  | succ k ih => simp only [pathRepeatLength,ih,Nat.succ_mul]; omega

def repeatedPath (q r : ℕ) : (k : ℕ)→OpenPathPartition (pathRepeatLength q r k)
  | 0 => .single (q+r)
  | k+1 => .split q (repeatedPath q r k)

def finSuccSumUnit (k : ℕ) : Fin (k+1)≃Unit⊕Fin k where
  toFun := Fin.cases (.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv i := by
    induction i using Fin.cases <;> rfl
  right_inv i := by
    rcases i with ⟨⟩ | i <;> rfl

def repeatedPathLeafEquiv (q r : ℕ) : (k : ℕ)→Fin (k+1)≃(repeatedPath q r k).Leaf
  | 0 => Equiv.ofUnique (Fin 1) Unit
  | k+1 => (finSuccSumUnit (k+1)).trans (Equiv.sumCongr (Equiv.refl Unit) (repeatedPathLeafEquiv q r k))

theorem repeatedPath_leafStart (q r k : ℕ) (i : Fin (k+1)) :
    (repeatedPath q r k).leafStart (repeatedPathLeafEquiv q r k i)=i.val*q := by
  induction k with
  | zero =>
    have h : i.val=0 := by have := i.isLt; omega
    change 0=i.val*q
    rw [h,Nat.zero_mul]
  | succ k ih =>
    induction i using Fin.cases with
    | zero => change 0=(0:ℕ)*q; simp
    | succ i =>
      change q+(repeatedPath q r k).leafStart (repeatedPathLeafEquiv q r k i)=(i.val+1)*q
      rw [ih,Nat.add_mul,one_mul,add_comm]

theorem repeatedPath_leafLength (q r k : ℕ) (i : Fin (k+1)) :
    (repeatedPath q r k).leafLength (repeatedPathLeafEquiv q r k i)=q+(if i.val=k then r else 0) := by
  induction k with
  | zero =>
    have h : i.val=0 := by have := i.isLt; omega
    change q+r=q+(if i.val=0 then r else 0)
    rw [ite_eq_left h]
  | succ k ih =>
    induction i using Fin.cases with
    | zero =>
      change q=q+(if (0:ℕ)=k+1 then r else 0)
      simp
    | succ i =>
      change (repeatedPath q r k).leafLength (repeatedPathLeafEquiv q r k i)=
        q+(if i.val+1=k+1 then r else 0)
      simp only [ih,Nat.add_right_cancel_iff]

theorem repeatedPath_minimumLength (q r k : ℕ) : (repeatedPath q r k).minimumLength q := by
  induction k with
  | zero => change q≤q+r; omega
  | succ k ih => exact ⟨le_rfl,ih⟩

def castLeafEquiv {L M : ℕ} (h : L=M) (P : OpenPathPartition L) :
    P.Leaf≃(cast (congrArg OpenPathPartition h) P).Leaf := by
  subst M
  exact Equiv.refl _

theorem castLeafEquiv_leafStart {L M : ℕ} (h : L=M) (P : OpenPathPartition L) (i : P.Leaf) :
    (cast (congrArg OpenPathPartition h) P).leafStart (castLeafEquiv h P i)=P.leafStart i := by
  subst M
  rfl

theorem castLeafEquiv_leafLength {L M : ℕ} (h : L=M) (P : OpenPathPartition L) (i : P.Leaf) :
    (cast (congrArg OpenPathPartition h) P).leafLength (castLeafEquiv h P i)=P.leafLength i := by
  subst M
  rfl

theorem balancedPath_length (L k : ℕ) :
    pathRepeatLength (L/(k+1)) (L%(k+1)) k=L := by
  rw [pathRepeatLength_eq,Nat.div_add_mod]

def balancedPath (L k : ℕ) : OpenPathPartition L :=
  cast (congrArg OpenPathPartition (balancedPath_length L k)) (repeatedPath (L/(k+1)) (L%(k+1)) k)

def balancedPathLeafEquiv (L k : ℕ) : Fin (k+1)≃(balancedPath L k).Leaf :=
  (repeatedPathLeafEquiv (L/(k+1)) (L%(k+1)) k).trans (castLeafEquiv (balancedPath_length L k) _)

theorem balancedPath_leafStart (L k : ℕ) (i : Fin (k+1)) :
    (balancedPath L k).leafStart (balancedPathLeafEquiv L k i)=i.val*(L/(k+1)) := by
  unfold balancedPathLeafEquiv
  exact (castLeafEquiv_leafStart (balancedPath_length L k) _ _).trans (repeatedPath_leafStart _ _ _ i)

theorem balancedPath_leafLength (L k : ℕ) (i : Fin (k+1)) :
    (balancedPath L k).leafLength (balancedPathLeafEquiv L k i)=L/(k+1)+(if i.val=k then L%(k+1) else 0) := by
  unfold balancedPathLeafEquiv
  exact (castLeafEquiv_leafLength (balancedPath_length L k) _ _).trans (repeatedPath_leafLength _ _ _ i)

theorem balancedPath_minimumLength (L k : ℕ) : (balancedPath L k).minimumLength (L/(k+1)) := by
  have h {N M : ℕ} (he : N=M) (P : OpenPathPartition N) (m : ℕ) :
      (cast (congrArg OpenPathPartition he) P).minimumLength m=P.minimumLength m := by
    subst M; rfl
  unfold balancedPath
  rw [h (balancedPath_length L k)]
  exact repeatedPath_minimumLength _ _ _

end NHBandPoisson.OpenPathPartition
