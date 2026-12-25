module

public import NHBandPoisson.BandPairStableFiber

/-! A joint representative with well-defined pointwise center variation. -/

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

noncomputable def bandMarkedPairStableChartDensity (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (p : ℂ × ℂ) : ℝ≥0∞ :=
  ∫⁻ u : BandPairLineCoordinates i,bandMarkedPairStableLineDensity q i a (p,u)

theorem measurable_bandMarkedPairStableChartDensity (q : BandPairPivots Spt W) (i a : Site W ℓ) :
    Measurable (bandMarkedPairStableChartDensity q i a) :=
  (measurable_bandMarkedPairStableLineDensity q i a).lintegral_prod_right'

theorem ae_bandMarkedPairStableChartDensity_eq (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (g : ℂ) :
    ∀ᵐ z : ℂ ∂volume,bandMarkedPairStableChartDensity q i a (z,g)=bandMarkedPairChartDensity q i a (z,g) := by
  let U := BandPairLineCoordinates i
  let D (p : ℂ × U) := bandMarkedPairStableLineDensity q i a ((p.1,g),p.2)
  let E (p : ℂ × U) := bandMarkedPairLineDensity q i a p.1 g p.2
  have hD : Measurable D := (measurable_bandMarkedPairStableLineDensity q i a).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hE : Measurable E := measurable_bandMarkedPairLineDensity_section q i a g
  have hSet : MeasurableSet {p : ℂ × U | D p=E p} := measurableSet_eq_fun hD hE
  have h : ∀ᵐ z : ℂ ∂volume, ∀ᵐ u : U ∂volume, D (z,u)=E (z,u) :=
    (Measure.ae_ae_comm (μ := (volume : Measure ℂ)) (ν := (volume : Measure U)) hSet).mpr
      (ae_of_all _ (ae_bandMarkedPairStableLineDensity_eq q i a g))
  filter_upwards [h] with z hz
  rw [bandMarkedPairChartDensity_eq_lineIntegral]
  exact lintegral_congr_ae hz

noncomputable def bandMarkedPairStableGapDensity (Spt : BandPairSupport ℓ) (i a : Site W ℓ) (p : ℂ × ℂ) : ℝ≥0∞ :=
  ∑ q : BandAdmissiblePairPivots Spt W,bandMarkedPairStableChartDensity q.val i a p

theorem measurable_bandMarkedPairStableGapDensity (Spt : BandPairSupport ℓ) (i a : Site W ℓ) :
    Measurable (bandMarkedPairStableGapDensity Spt i a) :=
  Finset.measurable_fun_sum _ fun q _ ↦ measurable_bandMarkedPairStableChartDensity q.val i a

theorem ae_bandMarkedPairStableGapDensity_eq (Spt : BandPairSupport ℓ) (i a : Site W ℓ) :
    bandMarkedPairStableGapDensity Spt i a =ᵐ[(volume : Measure ℂ).prod volume] bandMarkedPairGapDensity Spt i a := by
  have hSet : MeasurableSet {p : ℂ × ℂ | bandMarkedPairStableGapDensity Spt i a p=bandMarkedPairGapDensity Spt i a p} :=
    measurableSet_eq_fun (measurable_bandMarkedPairStableGapDensity Spt i a) (measurable_bandMarkedPairGapDensity Spt i a)
  apply (Measure.ae_prod_iff_ae_ae hSet).mpr
  apply (Measure.ae_ae_comm hSet).mpr
  apply ae_of_all
  intro g
  have h := eventually_all.mpr (fun q : BandAdmissiblePairPivots Spt W ↦
    ae_bandMarkedPairStableChartDensity_eq q.val i a g)
  filter_upwards [h] with z hz
  exact Finset.sum_congr rfl fun q _ ↦ hz q

theorem bandRowPairGapMeasure_eq_withStableDensity (Spt : BandPairSupport ℓ) (hW : 0<W) (hReg : BandPairRegularLaw Spt W) (i a : Site W ℓ) :
    bandRowPairGapMeasure Spt a=((volume : Measure ℂ).prod volume).withDensity (bandMarkedPairStableGapDensity Spt i a) :=
  (bandRowPairGapMeasure_eq_withDensity Spt hW hReg i a).trans (withDensity_congr_ae (ae_bandMarkedPairStableGapDensity_eq Spt i a).symm)

end NHBandPoisson
