module

public import NHBandPoisson.RevisedCoreEndIndex

/-! Resample both Gaussian end rows independently of all interior data.
The product probability space keeps an extra copy of the old end rows. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix

namespace NHBandPoisson

variable {I J : Type*}

open Classical in
def revisedCoreRefreshIndex (e : J ↪ I) : I ↪ (I ⊕ J) where
  toFun i := if hi : i ∈ range e then Sum.inr hi.choose else Sum.inl i
  inj' := by
    intro i j h
    dsimp only at h
    split_ifs at h with hi hj hj
    · exact hi.choose_spec.symm.trans ((congrArg e (Sum.inr.inj h)).trans hj.choose_spec)
    · exact Sum.inl.inj h

def revisedCoreRefresh (e : J ↪ I) (p : (I → ℂ) × (J → ℂ)) (i : I) :=
  Sum.elim p.1 p.2 (revisedCoreRefreshIndex e i)

theorem revisedCoreRefresh_in (e : J ↪ I) (p : (I → ℂ) × (J → ℂ)) (j : J) :
    revisedCoreRefresh e p (e j) = p.2 j := by
  have h : e j ∈ range e := ⟨j,rfl⟩
  simp only [revisedCoreRefresh,revisedCoreRefreshIndex,Function.Embedding.coeFn_mk,
    dite_eq_left h,e.injective h.choose_spec,Sum.elim_inr]

theorem revisedCoreRefresh_out (e : J ↪ I) (p : (I → ℂ) × (J → ℂ))
    (i : I) (hi : i ∉ range e) : revisedCoreRefresh e p i = p.1 i := by
  simp [revisedCoreRefresh,revisedCoreRefreshIndex,hi]

theorem revisedCoreRefresh_preserving [Fintype I] [Fintype J] (e : J ↪ I)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    MeasurePreserving (revisedCoreRefresh e)
      ((Measure.pi (fun _ : I ↦ ν)).prod (Measure.pi (fun _ : J ↦ ν)))
      (Measure.pi (fun _ : I ↦ ν)) :=
  (measurePreserving_pi_restrict_embedding (revisedCoreRefreshIndex e) ν).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J ↦ ν))

variable {W n : ℕ}

theorem revisedCoreEndLaw_ungroup (W : ℕ) :
    MeasurePreserving (fun X : BandMatrix W 2 ↦ fun ij : Site W 2 × Site W 2 ↦ X ij.1 ij.2)
      (revisedCoreEndLaw W) (Measure.pi (fun _ ↦ entryLaw W)) := by
  let e := (Equiv.sigmaEquivProd (Site W 2) (Site W 2)).symm
  rw [entryLaw_eq_circularGaussian]
  exact (measurePreserving_entryGroups e _).symm (entryGroupsMeasurableEquiv e)

/-- End resampling before applying the deterministic shift. -/
def revisedCoreRefill (hn : 2 ≤ n) (x : OpenDirectedEntry W n → ℂ) (Z : BandMatrix W 2) :=
  assembleOpen (revisedCoreRefresh (revisedCoreEndEntry W hn) (x,fun ij ↦ Z ij.1 ij.2))

theorem revisedCoreRefill_preserving (W : ℕ) (hn : 2 ≤ n) :
    MeasurePreserving (Function.uncurry (revisedCoreRefill (W:=W) hn))
      ((openSampleLaw W n).prod (revisedCoreEndLaw W)) (openMatrixLaw W n) := by
  have h : MeasurePreserving assembleOpen (openSampleLaw W n) (openMatrixLaw W n) :=
    ⟨(continuous_assembleOpen W n).measurable,rfl⟩
  exact h.comp ((revisedCoreRefresh_preserving (revisedCoreEndEntry W hn) (entryLaw W)).comp
    ((MeasurePreserving.id _).prod (revisedCoreEndLaw_ungroup W)))

theorem revisedCoreRefill_interior (hn : 2 ≤ n) (x : OpenDirectedEntry W n → ℂ)
    (Z : BandMatrix W 2) (i : Site W n) (hi : ¬ revisedCoreEnd i.1) (j : Site W n) :
    revisedCoreRefill hn x Z i j = assembleOpen x i j := by
  by_cases h : OpenAdjacent i.1 j.1
  · let p : OpenDirectedEntry W n := ⟨(i,j),h⟩
    simp only [revisedCoreRefill,assembleOpen,dite_eq_left h]
    exact revisedCoreRefresh_out _ _ p (revisedCoreEndEntry_off hn p hi)
  · simp [revisedCoreRefill,assembleOpen,h]

theorem revisedCoreRefill_end (hn : 2 ≤ n) (x : OpenDirectedEntry W n → ℂ)
    (Z : BandMatrix W 2) (i j : Site W 2) :
    revisedCoreRefill hn x Z (revisedCoreEnds W hn i) (revisedCorePair W hn i.1 j) = Z i j := by
  unfold revisedCoreRefill assembleOpen
  rw [dite_eq_left (revisedCorePair_adjacent hn i j)]
  exact revisedCoreRefresh_in (revisedCoreEndEntry W hn) _ (i,j)

theorem revisedCoreRefill_end_sum (hn : 2 ≤ n) (x : OpenDirectedEntry W n → ℂ)
    (Z : BandMatrix W 2) (i : Site W 2) (v : BandVector W n) :
    (revisedCoreRefill hn x Z *ᵥ v) (revisedCoreEnds W hn i) =
      Z i ⬝ᵥ (v ∘ revisedCorePair W hn i.1) := by
  let Y := revisedCoreRefill hn x Z
  let E := revisedCoreEnds W hn
  let F := revisedCorePair W hn i.1
  change (∑ j, Y (E i) j * v j) = ∑ j, Z i j * v (F j)
  rw [sum_eq_sum_embedding_of_zero_outside F]
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg (· * v (F j)) (revisedCoreRefill_end hn x Z i j)
  · intro j hj
    have h : ¬ OpenAdjacent (E i).1 j.1 := mt (revisedCorePair_range hn i.1 j).mpr hj
    simp [Y,revisedCoreRefill,assembleOpen,h]

end NHBandPoisson
