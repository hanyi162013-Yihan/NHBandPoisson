module

public import NHBandPoisson.GaussianPinnedLeftCandidate

/-! The conditioned row on a shared interval uses the prescribed
Gaussian sample law after reindexing the common noise. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem measurePreserving_intervalPinnedSample
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) (μ' : Measure (BandMatrix W r)) [IsProbabilityMeasure μ]
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ y : Site W r, R (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (hμ : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) μ μ') :
    let ν := Measure.pi (fun _ : AdjacentRowColumns R (e a) ↦ entryLaw W)
    let ν' := Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent a ↦ entryLaw W)
    MeasurePreserving
      (fun (p : BandMatrix W ℓ × (AdjacentRowColumns R (e a) → ℂ)) ↦
        (p.1.submatrix e e,p.2 ∘ intervalRowColumnsEquiv R e a hAdj hNoCut))
      (μ.prod ν) (μ'.prod ν') := by
  let I := AdjacentRowColumns OpenAdjacent a
  let J := AdjacentRowColumns R (e a)
  let f : I ≃ J := intervalRowColumnsEquiv R e a hAdj hNoCut
  have hν := measurePreserving_piCongrLeft (α := fun _ : I ↦ ℂ) (fun _ : I ↦ entryLaw W) f.symm
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) f.symm) =
      (fun ξ : J → ℂ ↦ ξ ∘ f) := by
    funext ξ i
    simpa only [f.symm_apply_apply,Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I ↦ ℂ) f.symm ξ (f i))
  rw [he] at hν
  exact hμ.prod hν

end NHBandPoisson
