module

public import NHBandPoisson.GaussianPinnedBoxRowMoment
public import NHBandPoisson.PinnedLeftIntervalMoment

/-! The left vector on the matrix with the pinned row resampled. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ r : ℕ}

abbrev AdjacentRowColumns (R : Fin ℓ → Fin ℓ → Prop) (a : Site W ℓ) :=
  BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) a

noncomputable def gaussianPinnedLeftCandidate (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : BoxRowColumns P a → ℂ) (x : Site W ℓ) : ℂ :=
  pinnedLeftFromRow A z a (gaussianPinnedBoxRowValue P A z a ξ) x

theorem measurable_gaussianPinnedLeftCandidate_apply (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) (a x : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × (BoxRowColumns P a → ℂ) ↦
      gaussianPinnedLeftCandidate P p.1 z a p.2 x) := by
  by_cases hx : x=a
  · subst x
    simp only [gaussianPinnedLeftCandidate,pinnedLeftFromRow_at_pin]
    exact measurable_const
  · let u : DeletedSite a := ⟨x,hx⟩
    change Measurable (fun p : BandMatrix W ℓ × (BoxRowColumns P a → ℂ) ↦
      pinnedLeftFromRow p.1 z a (gaussianPinnedBoxRowValue P p.1 z a p.2) u.val)
    simp_rw [pinnedLeftFromRow_apply]
    apply Measurable.neg
    exact Finset.measurable_fun_sum _ fun y _ ↦
      (measurable_gaussianPinnedBoxRowValue P z a y.val).mul
        ((measurable_boxMinorGreenEntry z a y u).comp measurable_fst)

@[simp] theorem gaussianPinnedLeftCandidate_at_pin (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : BoxRowColumns P a → ℂ) :
    gaussianPinnedLeftCandidate P A z a ξ a=1 := pinnedLeftFromRow_at_pin _ _ _ _

noncomputable def boxIntervalGaussianPinnedLeftDifference
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ y : Site W r, R (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (z : ℂ) (x : Site W r) (A : BandMatrix W ℓ) (ξ : AdjacentRowColumns R (e a) → ℂ) : ℂ :=
  let f := intervalRowColumnsEquiv R e a hAdj hNoCut
  gaussianPinnedLeftCandidate (fun p ↦ R p.1.1 p.2.1) A z (e a) ξ (e x) -
    gaussianPinnedLeftCandidate (fun p ↦ OpenAdjacent p.1.1 p.2.1) (A.submatrix e e) z a (ξ ∘ f) x

@[simp] theorem boxIntervalGaussianPinnedLeftDifference_at_pin
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ y : Site W r, R (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (z : ℂ) (A : BandMatrix W ℓ) (ξ : AdjacentRowColumns R (e a) → ℂ) :
    boxIntervalGaussianPinnedLeftDifference R e a hAdj hNoCut z a A ξ=0 := by
  simp only [boxIntervalGaussianPinnedLeftDifference,gaussianPinnedLeftCandidate_at_pin,sub_self]

end NHBandPoisson
