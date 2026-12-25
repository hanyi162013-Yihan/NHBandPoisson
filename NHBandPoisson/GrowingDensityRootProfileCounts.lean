module

public import NHBandPoisson.GrowingDensityRootForcedCofactor
public import NHBandPoisson.GrowingDensityPinnedReferenceBranch

/-! Root deletion changes the row and forced-label capacities in the
pin block. The transverse input columns have the same count at every block. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

abbrev GrowingDensityRootRemaining (s : Finset (KernelRetainedSites a n)) := {i // i∉s}

def growingDensityRootRowBlock (d : Site W (n+1)) (i : KernelRetainedSites a n) : Fin (n+1) :=
  (openCofactorRetainedOutput a d i).1

def growingDensityRootRemainingBlock (d : Site W (n+1))
    (s : Finset (KernelRetainedSites a n)) (i : GrowingDensityRootRemaining s) : Fin (n+1) :=
  growingDensityRootRowBlock d i.val

theorem growingDensityRootRowBlock_of_forced (d : Site W (n+1)) (i : KernelRetainedSites a n)
    (hi : i∈growingDensityRootForcedCoordinates a d) :
    growingDensityRootRowBlock d i=i.val.1 :=
  congrArg Prod.fst (openCofactorRetainedOutput_eq_of_transverse a d i
    ((mem_growingDensityRootForcedCoordinates a d i).mp hi))

def growingDensityRootRetainedRowEquiv (a : Fin W) (d : Site W (n+1)) :
    KernelRetainedSites a n ≃ DeletedSite d where
  toFun i := ⟨openCofactorRetainedOutput a d i,openCofactorRetainedOutput_ne a d i⟩
  invFun i := ⟨Equiv.swap (Fin.last n,a) d i.val,fun h ↦
    i.property ((Equiv.swap (Fin.last n,a) d).injective (by simpa using h))⟩
  left_inv i := by apply Subtype.ext; exact Equiv.swap_apply_self _ _ _
  right_inv i := by apply Subtype.ext; exact Equiv.swap_apply_self _ _ _

private theorem card_rootFin_ne (a : Fin W) : Fintype.card {j : Fin W // j≠a}=W-1 := by
  simp [Fintype.card_subtype_compl]

theorem card_growingDensityRootForcedBlock (r b : Fin (n+1)) (a d : Fin W) :
    ((growingDensityRootForcedCoordinates a (r,d)).filter (fun i ↦ i.val.1=b)).card=
      growingDensityPinnedForcedCapacity W r (decide (a≠d)) b := by
  let U := (growingDensityRootForcedCoordinates a (r,d)).filter (fun i ↦ i.val.1=b)
  let e : ↥U ≃ {j : Fin W // j≠a ∧ (b,j)≠(r,d)} :=
    { toFun := fun i ↦ by
        obtain ⟨hi,hb⟩ := Finset.mem_filter.mp i.property
        have hTrans : i.val.val.2≠a ∧ i.val.val≠(r,d) := by
          simpa only [growingDensityRootForcedCoordinates,Finset.mem_filter,Finset.mem_univ,true_and] using hi
        have he : i.val.val=(b,i.val.val.2) := Prod.ext hb rfl
        exact ⟨i.val.val.2,hTrans.1,fun h ↦ hTrans.2 (he.trans h)⟩
      invFun := fun j ↦ by
        let i : KernelRetainedSites a n := ⟨(b,j.val),fun hi ↦ j.property.1 (congrArg Prod.snd hi)⟩
        exact ⟨i,Finset.mem_filter.mpr ⟨by simp [growingDensityRootForcedCoordinates,i,j.property],rfl⟩⟩
      left_inv := fun i ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (Finset.mem_filter.mp i.property).2.symm rfl
      right_inv := fun _ ↦ rfl }
  change U.card=_
  rw [← Fintype.card_coe,Fintype.card_congr e]
  by_cases hb : b=r
  · subst b
    by_cases had : a=d
    · subst d
      rw [Fintype.card_congr (Equiv.subtypeEquivRight
        (p:=fun j : Fin W ↦ j≠a ∧ (r,j)≠(r,a)) (q:=fun j ↦ j≠a) (fun _ ↦ by simp)),card_rootFin_ne]
      simp [growingDensityPinnedForcedCapacity]
    · rw [Fintype.card_congr (Equiv.subtypeEquivRight
        (p:=fun j : Fin W ↦ j≠a ∧ (r,j)≠(r,d)) (q:=fun j ↦ j≠a ∧ j≠d) (fun _ ↦ by simp))]
      have he : Finset.univ.filter (fun j : Fin W ↦ j≠a ∧ j≠d)=(Finset.univ.erase a).erase d := by
        ext j
        simp [and_comm]
      rw [Fintype.card_subtype,he,Finset.card_erase_of_mem (by simp [Ne.symm had]),
        Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,Fintype.card_fin]
      simp [growingDensityPinnedForcedCapacity,had]
      omega
  · rw [Fintype.card_congr (Equiv.subtypeEquivRight
      (p:=fun j : Fin W ↦ j≠a ∧ (b,j)≠(r,d)) (q:=fun j ↦ j≠a) (fun _ ↦ by simp [hb])),
      card_rootFin_ne]
    simp [growingDensityPinnedForcedCapacity,hb]

theorem card_growingDensityRootRemainingBlock (r b : Fin (n+1)) (a d : Fin W)
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a (r,d)) :
    Fintype.card {i : GrowingDensityRootRemaining s // growingDensityRootRemainingBlock (r,d) s i=b}=
      growingDensityPinnedTableCapacity W r (kernelForcedLabelCount s) b := by
  let block := growingDensityRootRowBlock (a:=a) (r,d)
  let U := Finset.univ.filter (fun i : KernelRetainedSites a n ↦ block i=b)
  let V := s.filter (fun i : KernelRetainedSites a n ↦ i.val.1=b)
  let e : {i : GrowingDensityRootRemaining s // growingDensityRootRemainingBlock (r,d) s i=b} ≃ ↥(U\V) :=
    { toFun := fun i ↦ ⟨i.val.val,Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩,fun h ↦ i.val.property (Finset.mem_filter.mp h).1⟩⟩
      invFun := fun i ↦ by
        obtain ⟨hi,hV⟩ := Finset.mem_sdiff.mp i.property
        have hb : block i.val=b := (Finset.mem_filter.mp hi).2
        have hi' : i.val∉s := fun h ↦ hV (Finset.mem_filter.mpr ⟨h,
          (growingDensityRootRowBlock_of_forced (r,d) i.val (hs h)).symm.trans hb⟩)
        exact ⟨⟨i.val,hi'⟩,hb⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hV : V⊆U := by
    intro i hi
    obtain ⟨hin,hb⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (growingDensityRootRowBlock_of_forced (r,d) i (hs hin)).trans hb⟩
  have hU : U.card = W-(if b=r then 1 else 0) := by
    let e' : ↥U ≃ {i : DeletedSite ((r,d):Site W (n+1)) // i.val.1=b} :=
      Equiv.subtypeEquiv (growingDensityRootRetainedRowEquiv a (r,d))
        (fun i ↦ by simp [U,block,growingDensityRootRowBlock,growingDensityRootRetainedRowEquiv])
    let e'' : {i : DeletedSite ((r,d):Site W (n+1)) // i.val.1=b} ≃
        {j : Fin W // (b,j)≠(r,d)} :=
      { toFun := fun i ↦ by
          have he : i.val.val=(b,i.val.val.2) := Prod.ext i.property rfl
          exact ⟨i.val.val.2,fun h ↦ i.val.property (he.trans h)⟩
        invFun := fun j ↦ ⟨⟨(b,j.val),j.property⟩,rfl⟩
        left_inv := fun i ↦ by
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext i.property.symm rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe,Fintype.card_congr (e'.trans e'')]
    by_cases hb : b=r
    · subst b
      rw [Fintype.card_congr (Equiv.subtypeEquivRight
        (p:=fun j : Fin W ↦ (r,j)≠(r,d)) (q:=fun j ↦ j≠d) (fun _ ↦ by simp)),card_rootFin_ne]
      simp
    · let e''' : {j : Fin W // (b,j)≠(r,d)} ≃ Fin W :=
        Equiv.subtypeUnivEquiv (fun _ h ↦ hb (congrArg Prod.fst h))
      rw [Fintype.card_congr e''',Fintype.card_fin,ite_eq_right hb,Nat.sub_zero]
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_sdiff_of_subset hV,hU]
  rfl

def growingDensityRootRemainingAmplitude (s : Finset (KernelRetainedSites a n)) :
    Finset (GrowingDensityRootRemaining s) :=
  Finset.univ.filter (fun i ↦ i.val.val.2=a)

@[simp] theorem mem_growingDensityRootRemainingAmplitude (s : Finset (KernelRetainedSites a n))
    (i : GrowingDensityRootRemaining s) :
    i∈growingDensityRootRemainingAmplitude s ↔ i.val.val.2=a := by
  simp [growingDensityRootRemainingAmplitude]

def growingDensityRootRemainingBond (d : Site W (n+1))
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a d) :
    Fin n ↪ GrowingDensityRootRemaining s :=
  ⟨fun e ↦ ⟨openCofactorBondColumn a e,fun he ↦
      ((Finset.mem_filter.mp (hs he)).2.1) rfl⟩,
    fun _ _ h ↦ (openCofactorBondColumnEmbedding a).injective (congrArg Subtype.val h)⟩

theorem growingDensityRootRemainingAmplitude_eq_map (d : Site W (n+1))
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a d) :
    growingDensityRootRemainingAmplitude s=Finset.univ.map (growingDensityRootRemainingBond d s hs) := by
  ext i
  rw [mem_growingDensityRootRemainingAmplitude,Finset.mem_map]
  constructor
  · intro hi
    obtain ⟨e,_,he⟩ := Finset.mem_map.mp
      ((mem_openCofactorAmplitudeColumns a i.val).mpr hi)
    exact ⟨e,Finset.mem_univ _,Subtype.ext he⟩
  · rintro ⟨e,_,rfl⟩
    rfl

theorem card_growingDensityRootRemainingTransverse (d : Site W (n+1))
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a d)
    (b : Fin (n+1)) :
    Fintype.card {i : {i : GrowingDensityRootRemaining s // i∉growingDensityRootRemainingAmplitude s} //
      i.val.val.val.1=b}=kernelTransverseCapacity W (kernelForcedLabelCount s) b := by
  let U := kernelRetainedTransverseBlockSites a b
  let V := s.filter (fun i : KernelRetainedSites a n ↦ i.val.1=b)
  let e : {i : {i : GrowingDensityRootRemaining s // i∉growingDensityRootRemainingAmplitude s} //
      i.val.val.val.1=b} ≃ ↥(U\V) :=
    { toFun := fun i ↦ ⟨i.val.val.val,Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩,
          fun h ↦ i.val.property ((mem_growingDensityRootRemainingAmplitude s _).mpr h)⟩,
          fun h ↦ i.val.val.property (Finset.mem_filter.mp h).1⟩⟩
      invFun := fun i ↦ by
        obtain ⟨hi,hV⟩ := Finset.mem_sdiff.mp i.property
        obtain ⟨hBlock,hTrans⟩ := Finset.mem_filter.mp hi
        have hb := (Finset.mem_filter.mp hBlock).2
        have hin : i.val∉s := fun h ↦ hV (Finset.mem_filter.mpr ⟨h,hb⟩)
        let j : GrowingDensityRootRemaining s := ⟨i.val,hin⟩
        exact ⟨⟨j,fun h ↦ hTrans ((mem_growingDensityRootRemainingAmplitude s j).mp h)⟩,hb⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hV : V⊆U := by
    intro i hi
    obtain ⟨hin,hb⟩ := Finset.mem_filter.mp hi
    have hTrans : i.val.2≠a ∧ i.val≠d := by
      simpa only [growingDensityRootForcedCoordinates,Finset.mem_filter,Finset.mem_univ,true_and] using hs hin
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,hTrans.1⟩
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_sdiff_of_subset hV,card_kernelRetainedTransverseBlockSites]
  rfl

end NHBandPoisson
