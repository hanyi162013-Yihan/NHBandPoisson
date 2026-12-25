module

public import NHBandPoisson.BoxIntervalCutGeometry
public import Mathlib.Data.Finset.Preimage

/-! Deleting one site inside a box interval only removes crossing terms. -/

@[expose] public section

namespace NHBandPoisson

variable {W ℓ r : ℕ}

def minorCrossingPairsEmbedding (e : Site W r ↪ Site W ℓ) (a : Site W r) :
    (DeletedSite a × RestrictionExterior (restrictionOmitEmbedding e a)) ↪
      (Site W r × RestrictionExterior e) :=
  (Function.Embedding.subtype _).prodMap (restrictionOmitExteriorEquiv e a).toEmbedding

noncomputable def minorCrossingPairs (R : Fin ℓ → Fin ℓ → Prop)
    (e : Site W r ↪ Site W ℓ) (a : Site W r) :
    Finset (DeletedSite a × RestrictionExterior (restrictionOmitEmbedding e a)) :=
  (restrictionCrossingPairs R e).preimage (minorCrossingPairsEmbedding e a)
    (minorCrossingPairsEmbedding e a).injective.injOn

theorem mem_minorCrossingPairs_iff (R : Fin ℓ → Fin ℓ → Prop)
    (e : Site W r ↪ Site W ℓ) (a : Site W r) (u : DeletedSite a)
    (v : RestrictionExterior (restrictionOmitEmbedding e a)) :
    (u,v)∈minorCrossingPairs R e a ↔ R (e u.val).1 v.val.val.1 := by
  rw [minorCrossingPairs,Finset.mem_preimage]
  exact mem_restrictionCrossingPairs_iff R e u.val (restrictionOmitExteriorEquiv e a v)

theorem card_minorCrossingPairs_le (R : Fin ℓ → Fin ℓ → Prop) (e : Site W r ↪ Site W ℓ)
    (a : Site W r) :
    (minorCrossingPairs R e a).card≤(restrictionCrossingPairs R e).card := by
  classical
  let E := minorCrossingPairsEmbedding e a
  have h : (minorCrossingPairs R e a).map E ⊆ restrictionCrossingPairs R e := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_preimage.mp hv
  rw [← Finset.card_map (s := minorCrossingPairs R e a) E]
  exact Finset.card_le_card h

end NHBandPoisson
