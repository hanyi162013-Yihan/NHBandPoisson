module

public import NHBandPoisson.OpenPencilLogMoment
public import NHBandPoisson.GaussianPinnedSpectralRegularity

/-! The pinned physical Gaussian row has simple spectrum for almost
every exterior and spectral parameter. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_ae_openPencilPhysical_separable (hW : 0<W) (i : Site W ℓ) :
    let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
    let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
    let ρ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
    let ν := Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W)
    ∀ᵐ z : ℂ ∂volume, ∀ᵐ x ∂ρ,
      let A := assembleBoxRowExterior P i x
      let b (j : OpenRowColumns i) := pinnedRowCandidate A z i (e j)
      ∀ᵐ y ∂ν, (addGaussianRow A i e (gaussianRowAtAction b z y)).charpoly.Separable := by
  intro P e ρ ν
  let R := assembleSplitBoxRow P i
  let μ := openMatrixLaw W ℓ
  have hR : MeasurePreserving R (ρ.prod ν) μ :=
    ⟨(continuous_assembleSplitBoxRow P i).measurable,(openMatrixLaw_eq_map_splitBoxRow W ℓ i).symm⟩
  have hP := hR.prod (MeasurePreserving.id ν)
  filter_upwards [ae_ae_openGaussianPinnedBox_spectralRegular hW i] with z hz
  have hA := hP.quasiMeasurePreserving.ae hz
  have hA' := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hA)
  filter_upwards [hA'] with x hx
  obtain ⟨v,hv⟩ := hx.exists
  filter_upwards [hv] with y hy
  have hy' : (gaussianPinnedBoxMatrix P (R (x,v)) z i y).charpoly.Separable := hy.1
  rw [gaussianPinnedBoxMatrix_assembleSplitBoxRow] at hy'
  exact hy'

end NHBandPoisson
