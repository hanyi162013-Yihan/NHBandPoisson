module

public import NHBandPoisson.GaussianRowConditionStability
public import NHBandPoisson.PinnedIntervalCandidateLocality

/-! Couple the exact conditional Gaussian rows of a box and an
interior pin in its principal interval. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem gaussianRowAtAction_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (a v : J → ℂ) (z : ℂ) :
    gaussianRowAtAction (a ∘ e) z (v ∘ e) = gaussianRowAtAction a z v ∘ e := by
  have hNorm : (∑ j : I, ‖a (e j)‖^2) = ∑ j : J, ‖a j‖^2 :=
    Equiv.sum_comp e (fun j ↦ ‖a j‖^2)
  have hAct : gaussianRowAction (a ∘ e) (v ∘ e)=gaussianRowAction a v := by
    unfold gaussianRowAction
    exact Equiv.sum_comp e (fun j ↦ a j*v j)
  funext j
  simp only [gaussianRowAtAction,gaussianRowResidual,gaussianRowLift,Pi.add_apply,Pi.sub_apply,hAct,Function.comp_apply,hNorm]

noncomputable def intervalRowColumnsEquiv (R : Fin ℓ → Fin ℓ → Prop)
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x : Site W r, R (e a).1 (e x).1 ↔ OpenAdjacent a.1 x.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1) :
    BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a ≃
      BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) (e a) := by
  let I := BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a
  let J := BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) (e a)
  let f (x : I) : J := ⟨e x.val,(hAdj x.val).mpr x.property⟩
  refine Equiv.ofBijective f ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),?_⟩
  intro y
  have h : y.val∈Set.range e := by
    by_contra hn
    exact hNoCut ⟨y.val,hn⟩ y.property
  obtain ⟨x,hx⟩ := h
  have hy : R (e a).1 (e x).1 := hx.symm ▸ y.property
  exact ⟨⟨x,(hAdj x).mp hy⟩,Subtype.ext hx⟩

theorem intervalRowColumnsEquiv_val (R : Fin ℓ → Fin ℓ → Prop)
    (e : Site W r ↪ Site W ℓ) (a : Site W r) (hAdj) (hNoCut)
    (x : BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a) :
    (intervalRowColumnsEquiv R e a hAdj hNoCut x).val=e x.val := rfl

noncomputable def gaussianPinnedBoxRow (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : BoxRowColumns P a → ℂ) :
    BoxRowColumns P a → ℂ :=
  gaussianRowAtAction (fun j ↦ pinnedRowCandidate A z a j.val) z ξ

theorem norm_gaussianPinnedBoxRow_le (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ha : P (a,a))
    (ξ : BoxRowColumns P a → ℂ) (x : BoxRowColumns P a) :
    ‖gaussianPinnedBoxRow P A z a ξ x‖≤‖ξ x‖+(∑ j, ‖ξ j‖)+‖z‖ := by
  let F (j : BoxRowColumns P a) := pinnedRowCandidate A z a j.val
  have hF : 1≤gaussianRowNorm F :=
    one_le_gaussianRowNorm_of_pin F ⟨a,ha⟩ (pinnedRowCandidate_at_pin A z a)
  exact norm_gaussianRowAtAction_le F ξ z hF x

theorem norm_gaussianPinnedIntervalRow_sub_le (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x : Site W r, R (e a).1 (e x).1 ↔ OpenAdjacent a.1 x.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (A : BandMatrix W ℓ) (z : ℂ)
    (ξ : BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) (e a) → ℂ)
    (x : BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a) :
    let f := intervalRowColumnsEquiv R e a hAdj hNoCut
    ‖gaussianPinnedBoxRow (fun p ↦ R p.1.1 p.2.1) A z (e a) ξ (f x) -
       gaussianPinnedBoxRow (fun p ↦ OpenAdjacent p.1.1 p.2.1) (A.submatrix e e) z a (ξ ∘ f) x‖≤
      (4*(∑ j, ‖ξ (f j)‖)+3*‖z‖)*
        ∑ j : BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a,
          ‖boxIntervalPinnedCandidateDifference e z a j.val A‖ := by
  let I := BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a
  let J := BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) (e a)
  let f := intervalRowColumnsEquiv R e a hAdj hNoCut
  let aFull (j : J) := pinnedRowCandidate A z (e a) j.val
  let aSub (j : I) := pinnedRowCandidate (A.submatrix e e) z a j.val
  let i : I := ⟨a,Or.inl rfl⟩
  have hFull : 1≤gaussianRowNorm (aFull ∘ f) :=
    one_le_gaussianRowNorm_of_pin _ i (pinnedRowCandidate_at_pin A z (e a))
  have hSub : 1≤gaussianRowNorm aSub :=
    one_le_gaussianRowNorm_of_pin _ i (pinnedRowCandidate_at_pin (A.submatrix e e) z a)
  have hRow := congrFun (gaussianRowAtAction_reindex f aFull ξ z) x
  change ‖gaussianRowAtAction aFull z ξ (f x)-gaussianRowAtAction aSub z (ξ ∘ f) x‖≤_
  change gaussianRowAtAction (aFull ∘ f) z (ξ ∘ f) x=gaussianRowAtAction aFull z ξ (f x) at hRow
  rw [← hRow]
  refine (norm_gaussianRowAtAction_sub_le _ _ (ξ ∘ f) z hFull hSub x).trans ?_
  exact mul_le_mul_of_nonneg_left (gaussianRowNorm_le_sum_norm _) (by positivity)

end NHBandPoisson
