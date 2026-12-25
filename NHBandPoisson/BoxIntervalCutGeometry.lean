module

public import NHBandPoisson.RestrictionMinorGeometry
public import NHBandPoisson.PinnedRatioMoments

/-! The cut of a block interval meets only its two endpoint blocks. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W ℓ r : ℕ}

def intervalBoundaryBlocks (r : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun b ↦ b.val=0 ∨ b.val+1=r

def intervalBoundarySites (W r : ℕ) : Finset (Site W r) :=
  intervalBoundaryBlocks r ×ˢ Finset.univ

theorem mem_intervalBoundarySites_iff (u : Site W r) :
    u ∈ intervalBoundarySites W r ↔ u.1.val=0 ∨ u.1.val+1=r := by
  simp [intervalBoundarySites,intervalBoundaryBlocks,Finset.mem_product]

theorem card_intervalBoundarySites_le (W r : ℕ) :
    (intervalBoundarySites W r).card ≤ 2*W := by
  let e : Fin r ↪ ℕ := ⟨Fin.val,fun _ _ h ↦ Fin.ext h⟩
  have h : (intervalBoundaryBlocks r).map e ⊆ ({0,r-1} : Finset ℕ) := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hn
    have hVal : u.val=0 ∨ u.val+1=r := (Finset.mem_filter.mp hu).2
    rcases hVal with h₁ | h₂
    · exact Finset.mem_insert.mpr (Or.inl h₁)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by change u.val=r-1; omega)))
  have hCard : (intervalBoundaryBlocks r).card≤2 := by
    calc
      _ = ((intervalBoundaryBlocks r).map e).card := (Finset.card_map e).symm
      _ ≤ ({0,r-1} : Finset ℕ).card := Finset.card_le_card h
      _ ≤ 2 := by simpa using (Finset.card_insert_le 0 ({r-1} : Finset ℕ))
  unfold intervalBoundarySites
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right W hCard

def blockDistanceToIntervalEnds (b : Fin r) : ℕ := min b.val (r-1-b.val)

theorem blockDistanceToIntervalEnds_le (x u : Site W r) (hu : u∈intervalBoundarySites W r) :
    blockDistanceToIntervalEnds x.1 ≤ openBlockDistance x.1 u.1 := by
  rcases (mem_intervalBoundarySites_iff u).mp hu with h | h
  · unfold blockDistanceToIntervalEnds openBlockDistance
    rw [h,Nat.sub_zero,Nat.zero_sub,add_zero]
    exact min_le_left ..
  · have hx := x.1.isLt
    unfold blockDistanceToIntervalEnds openBlockDistance
    have hu' : u.1.val=r-1 := by omega
    rw [hu',Nat.sub_eq_zero_of_le (by omega : x.1.val≤r-1),zero_add]
    exact min_le_right ..

theorem mem_range_boxIntervalSiteEmbedding_iff (s : ℕ) (h : s+r≤ℓ) (v : Site W ℓ) :
    v ∈ Set.range (boxIntervalSiteEmbedding W s h) ↔ s≤v.1.val ∧ v.1.val<s+r := by
  constructor
  · rintro ⟨u,rfl⟩
    have hu := u.1.isLt
    change s≤s+u.1.val ∧ s+u.1.val<s+r
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨(⟨v.1.val-s,by omega⟩,v.2),?_⟩
    apply Prod.ext
    · apply Fin.ext
      change s+(v.1.val-s)=v.1.val
      omega
    · rfl

theorem openAdjacent_intervalExterior_boundary (s : ℕ) (h : s+r≤ℓ)
    (u : Site W r) (v : RestrictionExterior (boxIntervalSiteEmbedding W s h))
    (hAdj : OpenAdjacent (boxIntervalSiteEmbedding W s h u).1 v.val.1) :
    u ∈ intervalBoundarySites W r := by
  have hv := mt (mem_range_boxIntervalSiteEmbedding_iff s h v.val).mpr v.property
  have hu := u.1.isLt
  apply (mem_intervalBoundarySites_iff u).mpr
  rcases hAdj with hEq | hStep | hStep
  · have hV := congrArg Fin.val hEq
    change s+u.1.val=v.val.1.val at hV
    omega
  · change s+u.1.val+1=v.val.1.val at hStep
    omega
  · change v.val.1.val+1=s+u.1.val at hStep
    omega

theorem adjacent_intervalExterior_boundary (s : ℕ) (h : s+r≤ℓ)
    (u : Site W r) (v : RestrictionExterior (boxIntervalSiteEmbedding W s h))
    (hAdj : Adjacent (boxIntervalSiteEmbedding W s h u).1 v.val.1) :
    u ∈ intervalBoundarySites W r := by
  have hv := mt (mem_range_boxIntervalSiteEmbedding_iff s h v.val).mpr v.property
  have hu := u.1.isLt
  have hV := v.val.1.isLt
  apply (mem_intervalBoundarySites_iff u).mpr
  rcases hAdj with hEq | hStep | hStep
  · have hE := congrArg Fin.val hEq
    change s+u.1.val=v.val.1.val at hE
    omega
  · change (s+u.1.val+1)%ℓ=v.val.1.val at hStep
    by_cases ht : s+u.1.val+1<ℓ
    · rw [Nat.mod_eq_of_lt ht] at hStep
      omega
    · omega
  · change (v.val.1.val+1)%ℓ=s+u.1.val at hStep
    by_cases ht : v.val.1.val+1<ℓ
    · rw [Nat.mod_eq_of_lt ht] at hStep
      omega
    · have he : v.val.1.val+1=ℓ := by omega
      rw [he,Nat.mod_self] at hStep
      omega

noncomputable def restrictionCrossingPairs (R : Fin ℓ → Fin ℓ → Prop) (e : Site W r ↪ Site W ℓ) :
    Finset (Site W r × RestrictionExterior e) := by
  classical
  exact Finset.univ.filter fun b ↦ R (e b.1).1 b.2.val.1

theorem mem_restrictionCrossingPairs_iff (R : Fin ℓ → Fin ℓ → Prop) (e : Site W r ↪ Site W ℓ)
    (u : Site W r) (v : RestrictionExterior e) :
    (u,v) ∈ restrictionCrossingPairs R e ↔ R (e u).1 v.val.1 := by
  classical
  simp [restrictionCrossingPairs]

theorem card_restrictionCrossingPairs_le (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (e : Site W r ↪ Site W ℓ)
    (hBoundary : ∀ u : Site W r, ∀ v : RestrictionExterior e, R (e u).1 v.val.1 →
      u∈intervalBoundarySites W r)
    (hCard : ∀ a : Fin ℓ, (minorBlockNeighbors R a).card≤2) :
    (restrictionCrossingPairs R e).card ≤ 6*W^2 := by
  classical
  let F (u : Site W r) := (Finset.univ : Finset (RestrictionExterior e)).filter
    fun v ↦ R (e u).1 v.val.1
  let L (u : Site W r) : RestrictionExterior e ↪ DeletedSite (e u) :=
    ⟨fun v ↦ ⟨v.val, fun h ↦ v.property ⟨u,h.symm⟩⟩,fun _ _ h ↦ Subtype.ext (congrArg (fun v : DeletedSite (e u) ↦ v.val) h)⟩
  have hF (u : Site W r) : (F u).card≤3*W := by
    have hSub : (F u).map (L u) ⊆ activeMinorSites R (e u) := by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hp
      change v ∈ Finset.univ.filter (fun v : RestrictionExterior e ↦ R (e u).1 v.val.1) at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
    calc
      _ = ((F u).map (L u)).card := (Finset.card_map (L u)).symm
      _ ≤ (activeMinorSites R (e u)).card := Finset.card_le_card hSub
      _ ≤ _ := card_activeMinorSites_le R (e u) (hCard (e u).1)
  let J (u : Site W r) := (F u).image (fun v ↦ (u,v))
  have hCross : restrictionCrossingPairs R e ⊆ (intervalBoundarySites W r).biUnion J := by
    intro b hb
    obtain ⟨u,v⟩ := b
    have hr := (mem_restrictionCrossingPairs_iff R e u v).mp hb
    apply Finset.mem_biUnion.mpr
    exact ⟨u,hBoundary u v hr,Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩⟩
  calc
    _ ≤ ((intervalBoundarySites W r).biUnion J).card := Finset.card_le_card hCross
    _ ≤ ∑ u ∈ intervalBoundarySites W r, (J u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ intervalBoundarySites W r, 3*W :=
      Finset.sum_le_sum fun u _ ↦ Finset.card_image_le.trans (hF u)
    _ = (intervalBoundarySites W r).card*(3*W) := by simp
    _ ≤ (2*W)*(3*W) := Nat.mul_le_mul_right _ (card_intervalBoundarySites_le W r)
    _ = _ := by ring

end NHBandPoisson
