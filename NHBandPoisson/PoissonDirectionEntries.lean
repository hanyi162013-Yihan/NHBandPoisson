module

public import NHBandPoisson.PoissonDirectionNoise

/-! The ordinary and periodic laws induce the same entry law on the
homogeneous rows in an interior window. No bound on the number of
blocks is needed. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

variable {m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}


namespace DirectionRows

variable (R : DirectionRows i a p) (e : Site W n ↪ Site W L)

def pair (R : DirectionRows i a p) (e : Site W n ↪ Site W L) :
    (RowOffPin p × RevisedCoreIndex W a) ↪ Site W L × Site W L where
  toFun t := (R.global e t.1.val,directionRestrict e a t.2)
  inj' := fun _ _ h ↦ Prod.ext (Subtype.ext ((R.global e).injective (congrArg Prod.fst h)))
    ((directionRestrict e a).injective (congrArg Prod.snd h))

theorem entry_of_sample {E : Type*} [Fintype E] (f : (E → ℂ) → BandMatrix W L)
    (hf : Measurable f) (g : (RowOffPin p × RevisedCoreIndex W a) ↪ E)
    (hg : ∀ x j k, R.equations e (f x) j k = x (g (j,k))) :
    R.EntryLaw e ((Measure.pi (fun _ : E ↦ entryLaw W)).map f) := by
  have hm : Measurable (R.equations e) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦
      (measurable_pi_apply (directionRestrict e a k)).comp (measurable_pi_apply (R.global e j.val))
  refine ⟨hm,?_⟩
  refine Eq.trans (Measure.map_map hm hf) ?_
  have he : R.equations e ∘ f = fun x j k ↦ x (g (j,k)) :=
    funext fun x ↦ funext fun j ↦ funext fun k ↦ hg x j k
  exact (congrArg (fun G ↦ (Measure.pi (fun _ : E ↦ entryLaw W)).map G) he).trans
    (directionEntries_restrict g).map_eq

theorem entry_open : R.EntryLaw (Function.Embedding.refl _) (openMatrixLaw W n) := by
  let e := Function.Embedding.refl (Site W n)
  have h (t : RowOffPin p × RevisedCoreIndex W a) :
      OpenAdjacent (R.pair e t).1.1 (R.pair e t).2.1 := by
    change OpenAdjacent (R.sites t.1.val).1 t.2.val.1
    rw [R.block]
    exact t.2.property
  let g : (RowOffPin p × RevisedCoreIndex W a) ↪ OpenDirectedEntry W n :=
    ⟨fun t ↦ ⟨R.pair e t,h t⟩,fun _ _ hh ↦ (R.pair e).injective (congrArg Subtype.val hh)⟩
  apply R.entry_of_sample e assembleOpen (continuous_assembleOpen _ _).measurable g
  intro x j k
  change assembleOpen x (R.pair e (j,k)).1 (R.pair e (j,k)).2 = _
  simp [assembleOpen,h (j,k)]
  rfl

theorem entry_ring (s : ℕ) (hl : s+n ≤ L) :
    R.EntryLaw (boxIntervalSiteEmbedding W s hl) (matrixLaw W L) := by
  let e := boxIntervalSiteEmbedding W s hl
  have h (t : RowOffPin p × RevisedCoreIndex W a) :
      Adjacent (R.pair e t).1.1 (R.pair e t).2.1 := by
    apply openAdjacent_adjacent
    change OpenAdjacent (boxIntervalBlockEmbedding s hl (R.sites t.1.val).1)
      (boxIntervalBlockEmbedding s hl t.2.val.1)
    rw [R.block]
    rcases t.2.property with hh|hh|hh
    · exact Or.inl (congrArg (boxIntervalBlockEmbedding s hl) hh)
    · right; left
      change s + a.val + 1 = s + t.2.val.1.val
      omega
    · right; right
      change s + t.2.val.1.val + 1 = s + a.val
      omega
  let g : (RowOffPin p × RevisedCoreIndex W a) ↪ DirectedEntry W L :=
    ⟨fun t ↦ ⟨R.pair e t,h t⟩,fun _ _ hh ↦ (R.pair e).injective (congrArg Subtype.val hh)⟩
  apply R.entry_of_sample e assemble (continuous_assemble _ _).measurable g
  intro x j k
  change assemble x (R.pair e (j,k)).1 (R.pair e (j,k)).2 = _
  simp [assemble,h (j,k)]
  rfl

end DirectionRows

end NHBandPoisson

