module

public import NHBandPoisson.CrossoverArcDiscreteOccupation
public import NHBandPoisson.CrossoverArcSpatialRotation

/-! Equal half-open arcs give a disjoint partition of the ring lattice.
Each arc is contained in the corresponding rotated closed interval,
which can have one extra lattice site. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverArcLatticePartition (L q : ℕ) (j : Fin q) : Finset (Fin L) :=
  Finset.univ.filter (fun i ↦ i.val*q/L=j.val)

theorem mem_crossoverArcLatticePartition_iff {L q : ℕ} (hL : 0 < L) (j : Fin q) (i : Fin L) :
    i∈crossoverArcLatticePartition L q j ↔ j.val*L ≤ i.val*q ∧ i.val*q < (j.val+1)*L := by
  simp only [crossoverArcLatticePartition,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    exact ⟨(Nat.le_div_iff_mul_le hL).mp h.ge,(Nat.div_lt_iff_lt_mul hL).mp (by rw [h]; omega)⟩
  · intro h
    have h₀ := (Nat.le_div_iff_mul_le hL).mpr h.1
    have h₁ := (Nat.div_lt_iff_lt_mul hL).mpr h.2
    omega

theorem pairwiseDisjoint_crossoverArcLatticePartition (L q : ℕ) :
    Pairwise (fun i j : Fin q ↦ Disjoint (crossoverArcLatticePartition L q i)
      (crossoverArcLatticePartition L q j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [crossoverArcLatticePartition,Finset.mem_filter,Finset.mem_univ,true_and] at hz hz'
  exact hij (Fin.ext (hz.symm.trans hz'))

theorem biUnion_crossoverArcLatticePartition (L q : ℕ) (hq : 0 < q) :
    (Finset.univ : Finset (Fin q)).biUnion (crossoverArcLatticePartition L q)=Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,iff_true]
  have hL : 0 < L := Nat.zero_lt_of_lt i.isLt
  have h : i.val*q/L < q := (Nat.div_lt_iff_lt_mul hL).mpr
    (by rw [Nat.mul_comm q L]; exact Nat.mul_lt_mul_of_pos_right i.isLt hq)
  exact ⟨⟨i.val*q/L,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

private theorem crossoverArcLatticeStart_bounds {L q : ℕ} (hq : 0 < q) (j : Fin q) :
    let s := (j.val*L+q-1)/q
    j.val*L ≤ s*q ∧ s*q < j.val*L+q := by
  intro s
  have he := Nat.div_add_mod' (j.val*L+q-1) q
  change s*q+(j.val*L+q-1)%q=j.val*L+q-1 at he
  have hm := Nat.mod_lt (j.val*L+q-1) hq
  omega

def crossoverArcLatticeStart {L q : ℕ} (hq : 0 < q) (hqL : q ≤ L) (j : Fin q) : Fin L :=
  ⟨(j.val*L+q-1)/q,by
    have hu := (crossoverArcLatticeStart_bounds (L:=L) hq j).2
    have h := Nat.mul_le_mul_right L (show j.val+1 ≤ q by omega)
    have hc : j.val*L+q ≤ q*L := by
      calc
        _ ≤ j.val*L+L := Nat.add_le_add_left hqL _
        _ = (j.val+1)*L := by rw [Nat.add_mul,one_mul]
        _ ≤ _ := h
    exact Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_comm L q]; exact hu.trans_le hc)⟩

theorem crossoverArcLatticeStart_mem {L q : ℕ} (hq : 0 < q) (hqL : q ≤ L) (j : Fin q) :
    crossoverArcLatticeStart hq hqL j∈crossoverArcLatticePartition L q j := by
  rw [mem_crossoverArcLatticePartition_iff (hq.trans_le hqL)]
  obtain ⟨h₀,h₁⟩ := crossoverArcLatticeStart_bounds (L:=L) hq j
  refine ⟨h₀,h₁.trans_le ?_⟩
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add_left hqL _

def crossoverArcReciprocalLength {q : ℕ} (hq : 0 < q) : unitInterval :=
  ⟨(q:ℝ)⁻¹,inv_nonneg.mpr (Nat.cast_nonneg _),
    inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_le_of_lt hq))⟩

theorem mem_crossoverArcDiscreteInterval_reciprocal_iff {l q : ℕ} (hq : 0 < q)
    (i : Fin (l+1)) :
    i∈crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq) ↔
      i.val*q ≤ l+1 := by
  have hL : 0 < ((l+1:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_succ l
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [mem_crossoverArcDiscreteInterval_iff]
  change (i.val:ℝ)/((l+1:ℕ):ℝ) ≤ (q:ℝ)⁻¹ ↔ _
  rw [← one_div,div_le_div_iff₀ hL hqr,one_mul]
  exact_mod_cast (Iff.rfl : i.val*q ≤ l+1 ↔ i.val*q ≤ l+1)

theorem crossoverArcLatticePartition_subset_rotated_closed {l q : ℕ}
    (hq : 0 < q) (hqL : q ≤ l+1) (j : Fin q) :
    crossoverArcLatticePartition (l+1) q j ⊆
      crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
        (crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq)) := by
  intro i hi
  let L := l+1
  let s := crossoverArcLatticeStart hq hqL j
  have hL : 0 < L := Nat.zero_lt_succ l
  obtain ⟨hi₀,hi₁⟩ := (mem_crossoverArcLatticePartition_iff hL j i).mp hi
  obtain ⟨hs₀,hs₁⟩ := crossoverArcLatticeStart_bounds (L:=L) hq j
  change j.val*L ≤ s.val*q at hs₀
  change s.val*q < j.val*L+q at hs₁
  have hsi : s.val ≤ i.val := by
    have h := hs₁.trans_le (Nat.add_le_add_right hi₀ q)
    rw [show i.val*q+q=(i.val+1)*q by rw [Nat.add_mul,one_mul]] at h
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)
  let t : Fin L := ⟨i.val-s.val,(Nat.sub_le _ _).trans_lt i.isLt⟩
  have ht : t.val*q ≤ L := by
    change (i.val-s.val)*q ≤ L
    rw [Nat.sub_mul]
    rw [Nat.add_mul,one_mul] at hi₁
    omega
  have ht' : t∈crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq) :=
    (mem_crossoverArcDiscreteInterval_reciprocal_iff hq t).mpr ht
  have hEq : s+t=i := by
    apply Fin.ext
    rw [Fin.val_add,show s.val+t.val=i.val by dsimp [t]; omega,Nat.mod_eq_of_lt i.isLt]
  rw [← hEq]
  simpa only [add_comm t s] using (mem_crossoverArcRotateSet_add (t:=s)).mpr ht'

theorem mem_crossoverArcLatticePartition_add_of_mul_succ_le {l q : ℕ}
    (hq : 0 < q) (hqL : q ≤ l+1) (j : Fin q) (t : Fin (l+1))
    (ht : (t.val+1)*q ≤ l+1) :
    crossoverArcLatticeStart hq hqL j+t∈crossoverArcLatticePartition (l+1) q j := by
  let L := l+1
  let s := crossoverArcLatticeStart hq hqL j
  have hL : 0 < L := Nat.zero_lt_succ l
  obtain ⟨hs₀,hs₁⟩ := crossoverArcLatticeStart_bounds (L:=L) hq j
  change j.val*L ≤ s.val*q at hs₀
  change s.val*q < j.val*L+q at hs₁
  have hSpan : (s.val+t.val)*q < (j.val+1)*L := by
    simp only [Nat.add_mul,one_mul] at ht ⊢
    omega
  have hLt : s.val+t.val < L := by
    have h := Nat.mul_le_mul_right L (show j.val+1 ≤ q by omega)
    rw [Nat.mul_comm q L] at h
    exact Nat.lt_of_mul_lt_mul_right (hSpan.trans_le h)
  change s+t∈crossoverArcLatticePartition L q j
  rw [mem_crossoverArcLatticePartition_iff hL,Fin.val_add,Nat.mod_eq_of_lt hLt]
  exact ⟨hs₀.trans (Nat.mul_le_mul_right q (Nat.le_add_right _ _)),hSpan⟩

theorem crossoverArcRotatedClosed_sdiff_partition_subset_singleton {l q : ℕ}
    (hq : 0 < q) (hqL : q≤l+1) (j : Fin q) :
    crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
        (crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq)) \
        crossoverArcLatticePartition (l+1) q j ⊆
      {crossoverArcLatticeStart hq hqL j+Fin.ofNat (l+1) ((l+1)/q)} := by
  intro i hi
  let s := crossoverArcLatticeStart hq hqL j
  obtain ⟨hiV,hiB⟩ := Finset.mem_sdiff.mp hi
  have hEq : (i-s)+s=i := sub_add_cancel _ _
  let t := i-s
  have ht : t∈crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq) := by
    rw [← hEq] at hiV
    exact (mem_crossoverArcRotateSet_add (t:=s)).mp hiV
  have ht₁ := (Nat.le_div_iff_mul_le hq).mpr
    ((mem_crossoverArcDiscreteInterval_reciprocal_iff hq t).mp ht)
  have ht₂ : (l+1)/q < t.val+1 := by
    apply lt_of_not_ge
    intro he
    have h := mem_crossoverArcLatticePartition_add_of_mul_succ_le hq hqL j t
      ((Nat.le_div_iff_mul_le hq).mp he)
    rw [add_comm s t] at h
    exact hiB (by simpa only [t,sub_add_cancel] using h)
  have he : t.val=(l+1)/q := by omega
  have htEq : t=Fin.ofNat (l+1) ((l+1)/q) := Fin.ext
    (by simp only [Fin.val_ofNat,← he,Nat.mod_eq_of_lt t.isLt])
  apply Finset.mem_singleton.mpr
  rw [← htEq,add_comm s t]
  exact hEq.symm

theorem card_crossoverArcRotatedClosed_sdiff_partition_le_one {l q : ℕ}
    (hq : 0 < q) (hqL : q≤l+1) (j : Fin q) :
    (crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
        (crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq)) \
        crossoverArcLatticePartition (l+1) q j).card≤1 := by
  have h := Finset.card_le_card (crossoverArcRotatedClosed_sdiff_partition_subset_singleton hq hqL j)
  simpa only [Finset.card_singleton] using h

end NHBandPoisson
