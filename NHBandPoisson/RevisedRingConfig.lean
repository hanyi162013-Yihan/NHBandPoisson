module

public import NHBandPoisson.RevisedRingRowLower
public import NHBandPoisson.RevisedRingReserve
public import NHBandPoisson.RevisedRingHall
public import NHBandPoisson.RevisedOpenCondition

/-! A shared finite state space for the ring and the path. The count
in each missing cell is zero. Every represented row has exactly three
nominal cells, in the order left, center, right. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} [NeZero n] {P : Fin n → Fin n → Prop} [DecidableRel P]
  {physical : Finset (Fin n)}

structure BandShape (P : Fin n → Fin n → Prop) (physical : Finset (Fin n)) : Prop where
  size : 3 ≤ n
  refl : ∀ i, P i i
  symm : ∀ {i j}, P i j → P j i
  localize : ∀ {i j}, P i j → Adjacent i j
  interior : ∀ i ∉ physical, ∀ j, Adjacent i j → P i j

omit [NeZero n] in
theorem bandShape_ring (hn : 3≤n) : BandShape (n:=n) Adjacent ∅ :=
  ⟨hn,fun _ ↦ Or.inl rfl,adjacent_symm,id,fun _ _ _ h ↦ h⟩

abbrev Config (W n : ℕ) := (Fin n → Fin W) × Table (Fin n)

def capacity (l : Fin n → Fin W) (i : Fin n) := W-(l i).val

def carrier (P : Fin n → Fin n → Prop) [DecidableRel P] (W : ℕ) : Finset (Config W n) :=
  univ.biUnion fun l : Fin n → Fin W ↦
    (canonicalSupportedTables (capacity l) (capacity l) P).image (Prod.mk l)

def row (B : Table (Fin n)) (i : Fin n) : Fin 3 → ℕ := ![B i (i-1), B i i, B i (i+1)]

def energy (q : ℝ) (x : Config W n) (i : Fin n) :=
  rowCost W q (x.1 i).val (row x.2 i)

def encode (x : Config W n) (i : Fin n) : RowCode W :=
  Fin.cons ⟨(x.1 i).val,Nat.lt_succ_of_lt (x.1 i).isLt⟩
    (fun j : Fin 3 ↦ Fin.ofNat (W+1) (row x.2 i j))

def weight (q : ℝ) (r : Fin n → Fin n) (h : (Fin n → Fin W) → ℝ) (x : Config W n) :=
  h x.1 * designated r x.2 * ∏ i, rowWeight W q (x.1 i).val (row x.2 i)

variable {x : Config W n}

omit [NeZero n] in
theorem mem_carrier : x∈carrier P W ↔
    (∀ i, ∑ j, x.2 i j = capacity x.1 i) ∧
    (∀ j, ∑ i, x.2 i j = capacity x.1 j) ∧ (∀ i j, ¬P i j → x.2 i j = 0) := by
  rw [← mem_canonicalSupportedTables]
  rcases x with ⟨l,B⟩
  simp [carrier]

omit [NeZero n] in
theorem cell_le (hx : x∈carrier P W) (i j : Fin n) : x.2 i j ≤ W := by
  have h := single_le_sum (f:=x.2 i) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  exact (h.trans_eq ((mem_carrier.mp hx).1 i)).trans (Nat.sub_le _ _)

omit [DecidableRel P] in
theorem nominal_sum {M : Type*} [AddCommMonoid M] (hn : 3≤n) (i : Fin n) (f : Fin n → M)
    (hf : ∀ j, ¬Adjacent i j → f j=0) :
    ∑ j,f j = f (i-1)+f i+f (i+1) := by
  have h1 : (1:Fin n) ≠ 0 := by
    intro he
    have h := congrArg Fin.val he
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at h
    omega
  have h2 : (1:Fin n)+1 ≠ 0 := by
    intro he
    have h := congrArg Fin.val he
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n),
      Nat.mod_eq_of_lt (by omega : 1+1<n),Fin.val_zero] at h
    omega
  have hL : i-1≠i := fun h ↦ h1 (sub_eq_self.mp h)
  have hR : i≠i+1 := fun h ↦ h1 (add_eq_left.mp h.symm)
  have hLR : i-1 ≠ i+1 := by
    intro h
    have he := sub_eq_iff_eq_add.mp h
    rw [add_assoc] at he
    exact h2 (add_eq_left.mp he.symm)
  rw [← sum_subset (s₁:={i-1,i,i+1}) (subset_univ _) ?_]
  · rw [sum_insert (by simp [hL,hLR]),sum_insert (by simp [hR]),sum_singleton,add_assoc]
  · intro j _ hj
    apply hf
    intro h
    have hm := (mem_slotNeighbors _ _).mpr h
    simp only [slotNeighbors,mem_insert,mem_singleton] at hm hj
    tauto

theorem row_sum (hs : BandShape P physical) (hx : x∈carrier P W) (i : Fin n) :
    ∑ j,row x.2 i j = capacity x.1 i := by
  rw [← (mem_carrier.mp hx).1 i,nominal_sum hs.size i _
    (fun j h ↦ (mem_carrier.mp hx).2.2 i j (mt hs.localize h))]
  simp [row,Fin.sum_univ_succ,add_assoc]

theorem encode_injOn (hs : BandShape P physical) (W : ℕ) :
    Set.InjOn encode (carrier P W : Set (Config W n)) := by
  intro x hx y hy he
  have hr (x : Config W n) (h : x ∈ carrier P W) (i : Fin n) (j : Fin 3) :
      (encode x i j.succ).val = row x.2 i j := by
    change row x.2 i j % (W+1) = _
    apply Nat.mod_eq_of_lt
    exact Nat.lt_succ_of_le (((single_le_sum (f:=row x.2 i)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans_eq (row_sum hs h i)).trans (Nat.sub_le _ _))
  have hxy (i : Fin n) (j : Fin 3) : row x.2 i j = row y.2 i j :=
    (hr x hx i j).symm.trans ((congrArg (fun f ↦ (f i j.succ).val) he).trans (hr y hy i j))
  apply Prod.ext
  · exact funext fun i ↦ Fin.ext (congrArg (fun f ↦ (f i 0).val) he)
  · funext i j
    by_cases hij : P i j
    · have h := (adjacent_iff_add_one i j).mp (hs.localize hij)
      rcases h with rfl|h|h
      · exact hxy i 1
      · rw [← h]; exact hxy i 2
      · rw [show j=i-1 from eq_sub_iff_add_eq.mpr h]; exact hxy i 0
    · rw [(mem_carrier.mp hx).2.2 i j hij,(mem_carrier.mp hy).2.2 i j hij]

theorem weight_nonneg {q : ℝ} (hq : 0≤q) (r : Fin n → Fin n)
    {h : (Fin n → Fin W) → ℝ} (hh : ∀ l, 0≤h l) (x : Config W n) :
    0 ≤ weight q r h x := by
  unfold weight designated
  exact mul_nonneg (mul_nonneg (hh _) (prod_nonneg fun _ _ ↦ by positivity))
    (prod_nonneg fun _ _ ↦ rowWeight_nonneg hq)

end NHBandPoisson.RevisedRing
