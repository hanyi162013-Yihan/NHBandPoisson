module

public import NHBandPoisson.BandPairChartSplit
public import NHBandPoisson.PinnedSpectralCoordinate
public import Mathlib.MeasureTheory.Group.Prod

/-! Two spectral variables are separated from the projective coordinates.
Their common-shift coordinates are the first eigenvalue and the gap. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

abbrev BandPairLineCoordinates (i : Site W ℓ) := PinnedFreeCoordinates i × PinnedFreeCoordinates i

abbrev BandPairOtherCoordinates (q : BandPairPivots G W) (i : Site W ℓ) :=
  BandPairLineCoordinates i × BandPairFreeRows q

noncomputable def bandPairGapCoordinates (q : BandPairPivots G W) (i : Site W ℓ) :
    BandPairChartCoordinates q ≃ᵐ (ℂ × ℂ) × BandPairOtherCoordinates q i where
  toFun x :=
    let e := pinnedSpectralCoordinate i
    let (z,v) := e x.1.1
    let (w,u) := e x.1.2
    ((z,w-z),((v,u),x.2))
  invFun x :=
    let e := (pinnedSpectralCoordinate i).symm
    ((e (x.1.1,x.2.1.1),e (x.1.1+x.1.2,x.2.1.2)),x.2.2)
  left_inv x := by
    change (((pinnedSpectralCoordinate i).symm (pinnedSpectralCoordinate i x.1.1),
      (pinnedSpectralCoordinate i).symm (((pinnedSpectralCoordinate i x.1.1).1+
        ((pinnedSpectralCoordinate i x.1.2).1-(pinnedSpectralCoordinate i x.1.1).1)),
        (pinnedSpectralCoordinate i x.1.2).2)),x.2)=x
    simp [add_sub_cancel]
  right_inv x := by
    change ((_,_),(_,_))=x
    simp [MeasurableEquiv.apply_symm_apply]
  measurable_toFun := by
    let e := pinnedSpectralCoordinate i
    have h₁ : Measurable (fun x : BandPairChartCoordinates q ↦ e x.1.1) :=
      e.measurable.comp measurable_fst.fst
    have h₂ : Measurable (fun x : BandPairChartCoordinates q ↦ e x.1.2) :=
      e.measurable.comp measurable_fst.snd
    exact (h₁.fst.prodMk (h₂.fst.sub h₁.fst)).prodMk ((h₁.snd.prodMk h₂.snd).prodMk measurable_snd)
  measurable_invFun := by
    let e := (pinnedSpectralCoordinate i).symm
    exact ((e.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst.fst)).prodMk
      (e.measurable.comp ((measurable_fst.fst.add measurable_fst.snd).prodMk measurable_snd.fst.snd))).prodMk
        measurable_snd.snd

private theorem volume_preserving_pair_reorder
    (A B C D : Type*) [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] [SigmaFinite (volume : Measure D)] :
    MeasurePreserving (fun x : (A × B) × (C × D) ↦ ((x.1.1,x.2.1),(x.1.2,x.2.2))) volume volume := by
  let μa := (volume : Measure A)
  let μb := (volume : Measure B)
  let μc := (volume : Measure C)
  let μd := (volume : Measure D)
  have h₁ := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h₂ := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd).symm
  have h₃ : MeasurePreserving (fun x : A × ((B × C) × D) ↦ (x.1,((x.2.1.2,x.2.1.1),x.2.2)))
      (μa.prod ((μb.prod μc).prod μd)) (μa.prod ((μc.prod μb).prod μd)) :=
    (MeasurePreserving.id μa).prod (measurePreserving_swap.prod (MeasurePreserving.id μd))
  have h₄ := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h₅ := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

theorem measurePreserving_bandPairGapCoordinates (q : BandPairPivots G W) (i : Site W ℓ) :
    MeasurePreserving (bandPairGapCoordinates q i) volume volume := by
  let U := PinnedFreeCoordinates i
  let F := BandPairFreeRows q
  let μ := (volume : Measure ℂ)
  let ν := (volume : Measure (U×U))
  let γ := (volume : Measure F)
  have hSplit := (measurePreserving_pinnedSpectralCoordinate i).prod (measurePreserving_pinnedSpectralCoordinate i)
  have hR := volume_preserving_pair_reorder ℂ U ℂ U
  have hR' := (measurePreserving_prodAssoc (μ.prod μ) ν γ).comp
    ((hR.comp hSplit).prod (MeasurePreserving.id γ))
  exact ((measurePreserving_prod_sub μ μ).prod (MeasurePreserving.id (ν.prod γ))).comp hR'

end NHBandPoisson
