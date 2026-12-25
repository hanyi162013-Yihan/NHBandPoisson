module

public import NHBandPoisson.IntervalGaussianSampleLaw
public import NHBandPoisson.PinnedVectorZeroExtensionMoments

/-! Left and right vectors on the full box and its principal interval,
viewed on the same Gaussian sample space. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ r : ℕ}

abbrev GaussianPinnedSample (R : Fin ℓ → Fin ℓ → Prop) (a : Site W ℓ) :=
  BandMatrix W ℓ × (AdjacentRowColumns R a → ℂ)

noncomputable abbrev gaussianPinnedSampleLaw (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (a : Site W ℓ) (μ : Measure (BandMatrix W ℓ)) : Measure (GaussianPinnedSample R a) :=
  μ.prod (Measure.pi (fun _ : AdjacentRowColumns R a ↦ entryLaw W))

noncomputable def gaussianPinnedSampleLeft (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (p : GaussianPinnedSample R a) : BandVector W ℓ :=
  gaussianPinnedLeftCandidate (fun v ↦ R v.1.1 v.2.1) p.1 z a p.2

noncomputable def gaussianPinnedSampleRight (R : Fin ℓ → Fin ℓ → Prop)
    (z : ℂ) (a : Site W ℓ) (p : GaussianPinnedSample R a) : BandVector W ℓ :=
  pinnedRowCandidate p.1 z a

@[simp] theorem gaussianPinnedSampleLeft_at_pin (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (p : GaussianPinnedSample R a) :
    gaussianPinnedSampleLeft R z a p a=1 :=
  gaussianPinnedLeftCandidate_at_pin _ _ _ _ _

@[simp] theorem gaussianPinnedSampleRight_at_pin (R : Fin ℓ → Fin ℓ → Prop)
    (z : ℂ) (a : Site W ℓ) (p : GaussianPinnedSample R a) :
    gaussianPinnedSampleRight R z a p a=1 :=
  pinnedRowCandidate_at_pin _ _ _

theorem measurable_gaussianPinnedSampleLeft_apply (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a x : Site W ℓ) :
    Measurable (fun p : GaussianPinnedSample R a ↦ gaussianPinnedSampleLeft R z a p x) :=
  measurable_gaussianPinnedLeftCandidate_apply _ z a x

theorem measurable_gaussianPinnedSampleRight_apply (R : Fin ℓ → Fin ℓ → Prop)
    (z : ℂ) (a x : Site W ℓ) :
    Measurable (fun p : GaussianPinnedSample R a ↦ gaussianPinnedSampleRight R z a p x) :=
  (measurable_pinnedRowCandidate_value z a x).comp measurable_fst

noncomputable def gaussianPinnedSampleRestrict (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ y : Site W r, R (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (p : GaussianPinnedSample R (e a)) : GaussianPinnedSample OpenAdjacent a :=
  (p.1.submatrix e e,p.2 ∘ intervalRowColumnsEquiv R e a hAdj hNoCut)

theorem measurePreserving_gaussianPinnedSampleRestrict (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) (μ' : Measure (BandMatrix W r)) [IsProbabilityMeasure μ]
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ y : Site W r, R (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (hμ : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) μ μ') :
    MeasurePreserving (gaussianPinnedSampleRestrict R e a hAdj hNoCut)
      (gaussianPinnedSampleLaw R (e a) μ) (gaussianPinnedSampleLaw OpenAdjacent a μ') :=
  measurePreserving_intervalPinnedSample R μ μ' e a hAdj hNoCut hμ

end NHBandPoisson
