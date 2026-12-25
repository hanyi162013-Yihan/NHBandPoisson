module

public import NHBandPoisson.GaussianPinnedIntervalSample
public import NHBandPoisson.EntryMarginals

/-! The common row noise can be restricted at a boundary pin as well
as at an interior pin. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

variable {W ℓ r : ℕ}

def intervalRowColumnsEmbedding (R : Fin ℓ → Fin ℓ → Prop)
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x : Site W r, OpenAdjacent a.1 x.1 → R (e a).1 (e x).1) :
    AdjacentRowColumns OpenAdjacent a ↪ AdjacentRowColumns R (e a) where
  toFun x := ⟨e x.val,hAdj x.val x.property⟩
  inj' := fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))

def gaussianPinnedSampleRestrictNoise (R : Fin ℓ → Fin ℓ → Prop)
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x : Site W r, OpenAdjacent a.1 x.1 → R (e a).1 (e x).1)
    (p : GaussianPinnedSample R (e a)) : GaussianPinnedSample OpenAdjacent a :=
  (p.1.submatrix e e,p.2 ∘ intervalRowColumnsEmbedding R e a hAdj)

theorem measurePreserving_gaussianPinnedSampleRestrictNoise
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) (ν : Measure (BandMatrix W r)) [IsProbabilityMeasure μ]
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x : Site W r, OpenAdjacent a.1 x.1 → R (e a).1 (e x).1)
    (hμ : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) μ ν) :
    MeasurePreserving (gaussianPinnedSampleRestrictNoise R e a hAdj)
      (gaussianPinnedSampleLaw R (e a) μ) (gaussianPinnedSampleLaw OpenAdjacent a ν) :=
  hμ.prod (measurePreserving_pi_restrict_embedding (intervalRowColumnsEmbedding R e a hAdj) (entryLaw W))

theorem gaussianPinnedSampleRestrictNoise_eq_interior (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x : Site W r, R (e a).1 (e x).1 ↔ OpenAdjacent a.1 x.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1) :
    gaussianPinnedSampleRestrictNoise R e a (fun y ↦ (hAdj y).mpr) =
      gaussianPinnedSampleRestrict R e a hAdj hNoCut := by
  funext p
  apply Prod.ext rfl
  funext j
  apply congrArg p.2
  exact Subtype.ext ((intervalRowColumnsEquiv_val R e a hAdj hNoCut j).symm)

end NHBandPoisson
