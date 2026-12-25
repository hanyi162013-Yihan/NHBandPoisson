module

public import NHBandPoisson.BandPairRawLineDensity

/-! Split the regular chart density into line and free entry integrals. -/

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

noncomputable def bandMarkedPairLineDensity (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (z g : ℂ) (u : BandPairLineCoordinates i) : ℝ≥0∞ :=
  ∫⁻ b : BandPairFreeRows q, bandMarkedPairRestrictedFibreWeight q i a ((z,g),(u,b))

theorem measurable_bandMarkedPairLineDensity_section (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (g : ℂ) :
    Measurable (fun p : ℂ × BandPairLineCoordinates i ↦ bandMarkedPairLineDensity q i a p.1 g p.2) := by
  let X := ℂ × BandPairLineCoordinates i
  let Y := BandPairFreeRows q
  let T (p : X × Y) : (ℂ × ℂ) × BandPairOtherCoordinates q i :=
    ((p.1.1,g),(p.1.2,p.2))
  have hT : Measurable T :=
    (measurable_fst.fst.prodMk measurable_const).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have h := (measurable_bandMarkedPairRestrictedFibreWeight q i a).comp hT
  exact h.lintegral_prod_right'

theorem bandMarkedPairChartDensity_eq_lineIntegral (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (z g : ℂ) :
    bandMarkedPairChartDensity q i a (z,g)=
      ∫⁻ u : BandPairLineCoordinates i, bandMarkedPairLineDensity q i a z g u := by
  let G (p : BandPairOtherCoordinates q i) := bandMarkedPairRestrictedFibreWeight q i a ((z,g),p)
  have hG : Measurable G := (measurable_bandMarkedPairRestrictedFibreWeight q i a).comp
    (measurable_const.prodMk measurable_id)
  exact lintegral_prod G hG.aemeasurable

end NHBandPoisson
