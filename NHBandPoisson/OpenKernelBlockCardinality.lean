module

public import NHBandPoisson.OpenKernelLocalBondMoment
public import NHBandPoisson.SubsetBlockCounts

/-! The exact row and transverse-column capacities in both endpoint branches. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

def kernelRetainedBlockSites (a : Fin W) (b : Fin (n+1)) : Finset (KernelRetainedSites a n) :=
  Finset.univ.filter (fun r ↦ r.val.1=b)

def kernelForcedBlockSites (a d : Fin W) (b : Fin (n+1)) : Finset (KernelRetainedSites a n) :=
  (kernelForcedCoordinates a d n).filter (fun r ↦ r.val.1=b)

def kernelForcedLabelCount (s : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) : ℕ :=
  (s.filter fun r ↦ r.val.1=b).card

def kernelRetainedBlockSitesEquiv (a : Fin W) (b : Fin (n+1)) :
    ↥(kernelRetainedBlockSites a b) ≃ {j : Fin W // (b,j) ≠ (Fin.last n,a)} where
  toFun r := ⟨r.val.val.2,fun e ↦ by
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    exact r.val.property (Prod.ext ((Finset.mem_filter.mp r.property).2.trans e₁) e₂)⟩
  invFun j := ⟨⟨(b,j.val),j.property⟩,by simp [kernelRetainedBlockSites]⟩
  left_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Finset.mem_filter.mp r.property).2.symm rfl
  right_inv _ := rfl

def kernelForcedBlockSitesEquiv (a d : Fin W) (b : Fin (n+1)) :
    ↥(kernelForcedBlockSites a d b) ≃ {j : Fin W // j≠a ∧ (b,j) ≠ (Fin.last n,d)} where
  toFun r := by
    let hr := (Finset.mem_filter.mp r.property)
    obtain ⟨ha,hd⟩ := (mem_kernelForcedCoordinates a d r.val).mp hr.1
    exact ⟨r.val.val.2,ha,fun e ↦ by
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      exact hd (Prod.ext (hr.2.trans e₁) e₂)⟩
  invFun j := by
    let r : KernelRetainedSites a n := ⟨(b,j.val),fun e ↦ j.property.1 (congrArg Prod.snd e)⟩
    exact ⟨r,Finset.mem_filter.mpr ⟨(mem_kernelForcedCoordinates a d r).mpr j.property,rfl⟩⟩
  left_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Finset.mem_filter.mp r.property).2.symm rfl
  right_inv _ := rfl

private theorem card_fin_ne (a : Fin W) : Fintype.card {j : Fin W // j≠a} = W-1 := by
  rw [Fintype.card_subtype]
  have he : Finset.univ.filter (fun j : Fin W ↦ j≠a) = Finset.univ.erase a := by ext j; simp
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,Fintype.card_fin]

private theorem card_fin_ne_ne (a d : Fin W) (h : a≠d) :
    Fintype.card {j : Fin W // j≠a ∧ j≠d} = W-2 := by
  rw [Fintype.card_subtype]
  have he : Finset.univ.filter (fun j : Fin W ↦ j≠a ∧ j≠d) = (Finset.univ.erase a).erase d := by
    ext j
    simp [and_comm]
  rw [he,Finset.card_erase_of_mem (by simp [Ne.symm h]),Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ,Fintype.card_fin]
  omega

/-- Only the terminal block loses a row when the anchor is deleted. -/
theorem card_kernelRetainedBlockSites (a : Fin W) (b : Fin (n+1)) :
    (kernelRetainedBlockSites a b).card = W - if b=Fin.last n then 1 else 0 := by
  rw [← Fintype.card_coe,Fintype.card_congr (kernelRetainedBlockSitesEquiv a b)]
  by_cases hb : b=Fin.last n
  · subst b
    have e : {j : Fin W // ((Fin.last n,j) : Site W (n+1)) ≠ (Fin.last n,a)} ≃ {j : Fin W // j≠a} :=
      Equiv.subtypeEquivRight (fun _ ↦ by simp)
    rw [Fintype.card_congr e,card_fin_ne,ite_eq_left rfl]
  · have e : {j : Fin W // ((b,j) : Site W (n+1)) ≠ (Fin.last n,a)} ≃ Fin W :=
      Equiv.subtypeUnivEquiv (fun j e ↦ hb (congrArg Prod.fst e))
    rw [Fintype.card_congr e,Fintype.card_fin,ite_eq_right hb,Nat.sub_zero]

/-- Every regular block offers W-1 forced transverse labels. An omitted
transverse row reduces the terminal count to W-2. -/
theorem card_kernelForcedBlockSites (a d : Fin W) (b : Fin (n+1)) :
    (kernelForcedBlockSites a d b).card = W - if b=Fin.last n ∧ a≠d then 2 else 1 := by
  rw [← Fintype.card_coe,Fintype.card_congr (kernelForcedBlockSitesEquiv a d b)]
  by_cases hb : b=Fin.last n
  · subst b
    by_cases h : a=d
    · subst d
      have e : {j : Fin W // j≠a ∧ ((Fin.last n,j) : Site W (n+1)) ≠ (Fin.last n,a)} ≃
          {j : Fin W // j≠a} := Equiv.subtypeEquivRight (fun _ ↦ by simp)
      rw [Fintype.card_congr e,card_fin_ne]
      simp
    · have e : {j : Fin W // j≠a ∧ ((Fin.last n,j) : Site W (n+1)) ≠ (Fin.last n,d)} ≃
          {j : Fin W // j≠a ∧ j≠d} := Equiv.subtypeEquivRight (fun _ ↦ by simp)
      rw [Fintype.card_congr e,card_fin_ne_ne a d h,ite_eq_left ⟨rfl,h⟩]
  · have e : {j : Fin W // j≠a ∧ ((b,j) : Site W (n+1)) ≠ (Fin.last n,d)} ≃ {j : Fin W // j≠a} :=
      Equiv.subtypeEquivRight (fun _ ↦ by simp [hb])
    rw [Fintype.card_congr e,card_fin_ne]
    simp [hb]

private theorem kernelForcedLabels_subset_block (s : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) :
    s.filter (fun r ↦ r.val.1=b) ⊆ kernelRetainedBlockSites a b := by
  intro r hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hr).2⟩

theorem kernelForcedLabelCount_le (d : Fin W) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (b : Fin (n+1)) :
    kernelForcedLabelCount s b ≤ W - if b=Fin.last n ∧ a≠d then 2 else 1 := by
  rw [← card_kernelForcedBlockSites a d b]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hs)

theorem kernelSurvivingRowCount_eq (s : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) :
    kernelSurvivingRowCount s b = W - (if b=Fin.last n then 1 else 0) - kernelForcedLabelCount s b := by
  let U := Finset.univ.filter (fun r : KernelUnforcedSites s ↦ kernelUnforcedBlock r=b)
  let S := s.filter (fun r ↦ r.val.1=b)
  let V := kernelRetainedBlockSites a b \ S
  let e : ↥U ≃ ↥V :=
    { toFun := fun r ↦ ⟨r.val.val, by
        have hb : r.val.val.val.1=b := (Finset.mem_filter.mp r.property).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
          fun h ↦ r.val.property (Finset.mem_filter.mp h).1⟩⟩
      invFun := fun r ↦ by
        obtain ⟨hr,hs⟩ := Finset.mem_sdiff.mp r.property
        have hb := (Finset.mem_filter.mp hr).2
        have hn : r.val ∉ s := fun h ↦ hs (Finset.mem_filter.mpr ⟨h,hb⟩)
        exact ⟨⟨r.val,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
      left_inv := fun r ↦ by apply Subtype.ext; exact Subtype.ext rfl
      right_inv := fun r ↦ Subtype.ext rfl }
  have hc : U.card = V.card := by simpa only [Fintype.card_coe] using Fintype.card_congr e
  change U.card = _
  rw [hc,Finset.card_sdiff_of_subset (kernelForcedLabels_subset_block s b),card_kernelRetainedBlockSites]
  rfl

def kernelRetainedTransverseBlockSites (a : Fin W) (b : Fin (n+1)) : Finset (KernelRetainedSites a n) :=
  (kernelRetainedBlockSites a b).filter (fun r ↦ r.val.2 ≠ a)

theorem card_kernelRetainedTransverseBlockSites (a : Fin W) (b : Fin (n+1)) :
    (kernelRetainedTransverseBlockSites a b).card = W-1 := by
  let e : ↥(kernelRetainedTransverseBlockSites a b) ≃ {j : Fin W // j≠a} :=
    { toFun := fun r ↦ ⟨r.val.val.2,(Finset.mem_filter.mp r.property).2⟩
      invFun := fun j ↦ ⟨⟨(b,j.val),fun e ↦ j.property (congrArg Prod.snd e)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,j.property⟩⟩
      left_inv := fun r ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (Finset.mem_filter.mp (Finset.mem_filter.mp r.property).1).2.symm rfl
      right_inv := fun j ↦ Subtype.ext rfl }
  rw [← Fintype.card_coe,Fintype.card_congr e,card_fin_ne]

/-- Deleting a transverse output row leaves its input column. The number
of transverse columns in every block is W-1 minus its forced choices. -/
theorem card_kernelUnforcedTransverseColumnFiber (d : Fin W) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (b : Fin (n+1)) :
    Fintype.card {j : {i : KernelUnforcedSites s // i ∉ kernelUnforcedAmplitudeColumns s} //
      kernelUnforcedBlock j.val=b} = W-1-kernelForcedLabelCount s b := by
  let U := {j : {i : KernelUnforcedSites s // i ∉ kernelUnforcedAmplitudeColumns s} //
    kernelUnforcedBlock j.val=b}
  let S := s.filter (fun r ↦ r.val.1=b)
  let V := kernelRetainedTransverseBlockSites a b \ S
  let e : U ≃ ↥V :=
    { toFun := fun j ↦ ⟨j.val.val.val, by
        have hb : j.val.val.val.val.1=b := j.property
        have ht : j.val.val.val.val.2 ≠ a := fun h ↦ j.val.property
          ((mem_kernelUnforcedAmplitudeColumns s j.val.val).mpr h)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,ht⟩,
          fun h ↦ j.val.val.property (Finset.mem_filter.mp h).1⟩⟩
      invFun := fun j ↦ by
        obtain ⟨hr,hss⟩ := Finset.mem_sdiff.mp j.property
        obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hr
        have hb := (Finset.mem_filter.mp hb).2
        have hns : j.val ∉ s := fun h ↦ hss (Finset.mem_filter.mpr ⟨h,hb⟩)
        let r : KernelUnforcedSites s := ⟨j.val,hns⟩
        have har : r ∉ kernelUnforcedAmplitudeColumns s := fun h ↦ ha ((mem_kernelUnforcedAmplitudeColumns s r).mp h)
        exact ⟨⟨r,har⟩,hb⟩
      left_inv := fun j ↦ by apply Subtype.ext; apply Subtype.ext; exact Subtype.ext rfl
      right_inv := fun j ↦ Subtype.ext rfl }
  have hsub : S ⊆ kernelRetainedTransverseBlockSites a b := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨kernelForcedLabels_subset_block s b hj,
      ((mem_kernelForcedCoordinates a d j).mp (hs (Finset.mem_filter.mp hj).1)).1⟩
  change Fintype.card U = _
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_sdiff_of_subset hsub,card_kernelRetainedTransverseBlockSites]
  rfl

end NHBandPoisson
