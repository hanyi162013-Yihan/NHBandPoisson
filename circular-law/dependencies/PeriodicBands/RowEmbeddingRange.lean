module

public import PeriodicBands.PartialRowDeterminant

/-! # A row matching indexed by its image column set and bijection -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowEmbeddingRange (I : Finset ι) (f : I ↪ ι) : Finset ι :=
  Finset.univ.image f

theorem rowEmbeddingRange_card (I : Finset ι) (f : I ↪ ι) :
    (rowEmbeddingRange I f).card = I.card := by
  simp [rowEmbeddingRange, Finset.card_image_of_injective _ f.injective]

def rowEmbeddingRangeSet (I : Finset ι) (f : I ↪ ι) : Set.powersetCard ι I.card :=
  Set.powersetCard.ofCard (rowEmbeddingRange_card I f)

def rowEmbeddingRangeEquiv (I : Finset ι) (f : I ↪ ι) : I ≃ (rowEmbeddingRange I f) :=
  Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨by
      intro i j h
      exact f.injective (congrArg Subtype.val h), by
      intro j
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
      exact ⟨i, Subtype.ext hi⟩⟩

def rowEmbeddingOfBijection (I : Finset ι) (J : Set.powersetCard ι I.card)
    (e : I ≃ J.val) : I ↪ ι where
  toFun i := (e i).val
  inj' := fun i j h => e.injective (Subtype.ext h)

theorem rowEmbeddingRange_of_bijection (I : Finset ι) (J : Set.powersetCard ι I.card)
    (e : I ≃ J.val) : rowEmbeddingRange I (rowEmbeddingOfBijection I J e) = J.val := by
  ext j
  simp only [rowEmbeddingRange, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact hi ▸ (e i).property
  · intro hj
    exact ⟨e.symm ⟨j, hj⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

def rowEmbeddingImageEquiv (I : Finset ι) :
    (Σ J : Set.powersetCard ι I.card, (I ≃ J.val)) ≃ (I ↪ ι) :=
  Equiv.ofBijective (fun z => rowEmbeddingOfBijection I z.1 z.2)
    ⟨by
      intro z z' h
      obtain ⟨J, e⟩ := z
      obtain ⟨K, g⟩ := z'
      have hJK : J = K := by
        apply Subtype.ext
        have hr := congrArg (rowEmbeddingRange I) h
        simpa only [rowEmbeddingRange_of_bijection] using hr
      subst K
      have heg : e = g := by
        apply Equiv.ext
        intro i
        apply Subtype.ext
        exact DFunLike.congr_fun h i
      subst g
      rfl, by
      intro f
      refine ⟨⟨rowEmbeddingRangeSet I f, rowEmbeddingRangeEquiv I f⟩, ?_⟩
      apply DFunLike.ext
      intro i
      rfl⟩

theorem row_matching_permutation_mem_iff (I : Finset ι) (f : I ↪ ι) (i : ι) :
    rowMatchingPermutation I f i ∈ rowEmbeddingRange I f ↔ i ∈ I := by
  constructor
  · intro hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    have hσj := rowMatchingPermutation_apply I f j
    have hEq : j.val = i := (rowMatchingPermutation I f).injective (hσj.trans hj)
    exact hEq ▸ j.property
  · intro hi
    exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, (rowMatchingPermutation_apply I f ⟨i, hi⟩).symm⟩

def rowMatchingComplementEquiv (I : Finset ι) (f : I ↪ ι) :
    {i : ι // ¬selectedRowPredicate I i} ≃ ↥((rowEmbeddingRange I f)ᶜ : Finset ι) :=
  Equiv.subtypeEquiv (rowMatchingPermutation I f) (by
    intro i
    simp only [Finset.mem_compl, selectedRowPredicate, row_matching_permutation_mem_iff])

end PeriodicBands
