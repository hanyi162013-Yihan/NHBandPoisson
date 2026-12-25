module

public import NHBandPoisson.BandPairChartUnlabelled
public import NHBandPoisson.BandPairGapCoordinates

/-! The density of the marked pair point process in center and gap
coordinates is the integral over the remaining chart coordinates. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

noncomputable def bandMarkedPairRestrictedFibreWeight (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (p : (ℂ × ℂ) × BandPairOtherCoordinates q i) : ℝ≥0∞ :=
  (bandPairChartRegularDomain q i).indicator (bandMarkedPairChartWeight q i a)
    ((bandPairGapCoordinates q i).symm p)

theorem measurable_bandMarkedPairRestrictedFibreWeight (q : BandPairPivots Spt W) (i a : Site W ℓ) :
    Measurable (bandMarkedPairRestrictedFibreWeight q i a) :=
  ((measurable_bandMarkedPairChartWeight q i a).indicator
    (measurableSet_bandPairChartRegularDomain q i)).comp (bandPairGapCoordinates q i).symm.measurable

noncomputable def bandMarkedPairChartDensity (q : BandPairPivots Spt W) (i a : Site W ℓ)
    (p : ℂ × ℂ) : ℝ≥0∞ :=
  ∫⁻ t : BandPairOtherCoordinates q i, bandMarkedPairRestrictedFibreWeight q i a (p,t)

theorem measurable_bandMarkedPairChartDensity (q : BandPairPivots Spt W) (i a : Site W ℓ) :
    Measurable (bandMarkedPairChartDensity q i a) :=
  (measurable_bandMarkedPairRestrictedFibreWeight q i a).lintegral_prod_right'

set_option maxHeartbeats 1200000 in
theorem lintegral_bandMarkedPair_regularChart_eq_density (q : BandPairPivots Spt W)
    (i a : Site W ℓ) {H : ℂ × ℂ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x in bandPairChartRegularDomain q i,
      bandMarkedPairChartWeight q i a x*H (x.1.1 i,x.1.2 i-x.1.1 i)) =
      ∫⁻ p, bandMarkedPairChartDensity q i a p*H p := by
  let S := bandPairChartRegularDomain q i
  let E := bandPairGapCoordinates q i
  let T := bandMarkedPairChartWeight q i a
  let W₀ := bandMarkedPairRestrictedFibreWeight q i a
  let F (x : BandPairChartCoordinates q) := T x*H (E x).1
  have hS : MeasurableSet S := measurableSet_bandPairChartRegularDomain q i
  have hF : Measurable F := (measurable_bandMarkedPairChartWeight q i a).mul
    (hH.comp E.measurable.fst)
  have hMass : S.indicator F ∘ E.symm = fun p ↦ W₀ p*H p.1 := by
    funext p
    change S.indicator F (E.symm p)=S.indicator T (E.symm p)*H p.1
    by_cases h : E.symm p∈S
    · rw [indicator_of_mem h,indicator_of_mem h]
      simp only [F,MeasurableEquiv.apply_symm_apply]
    · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  change (∫⁻ x in S, F x)=_
  rw [← lintegral_indicator hS,← (measurePreserving_bandPairGapCoordinates q i).symm.lintegral_comp
    (hF.indicator hS)]
  change (∫⁻ p, (S.indicator F ∘ E.symm) p)=_
  rw [hMass]
  have hW₀ : Measurable W₀ := measurable_bandMarkedPairRestrictedFibreWeight q i a
  have hFull : Measurable (fun p : (ℂ × ℂ) × BandPairOtherCoordinates q i ↦ W₀ p*H p.1) :=
    hW₀.mul (hH.comp measurable_fst)
  change (∫⁻ p, W₀ p*H p.1 ∂(volume : Measure (ℂ × ℂ)).prod
    (volume : Measure (BandPairOtherCoordinates q i)))=_
  rw [lintegral_prod _ hFull.aemeasurable]
  apply lintegral_congr
  intro p
  change (∫⁻ y : BandPairOtherCoordinates q i, (W₀ ∘ Prod.mk p) y * H p)=
    (∫⁻ y : BandPairOtherCoordinates q i, (W₀ ∘ Prod.mk p) y) * H p
  exact lintegral_mul_const (H p) (hW₀.comp measurable_prodMk_left)

noncomputable def bandMarkedPairGapDensity (Spt : BandPairSupport ℓ) (i a : Site W ℓ) (p : ℂ × ℂ) : ℝ≥0∞ :=
  ∑ q : BandAdmissiblePairPivots Spt W, bandMarkedPairChartDensity q.val i a p

theorem measurable_bandMarkedPairGapDensity (Spt : BandPairSupport ℓ) (i a : Site W ℓ) :
    Measurable (bandMarkedPairGapDensity Spt i a) :=
  Finset.measurable_fun_sum _ (fun q _ ↦ measurable_bandMarkedPairChartDensity q.val i a)

theorem bandRowPairGapMeasure_eq_withDensity (Spt : BandPairSupport ℓ) (hW : 0<W) (hReg : BandPairRegularLaw Spt W) (i a : Site W ℓ) :
    bandRowPairGapMeasure Spt a=
      ((volume : Measure ℂ).prod volume).withDensity (bandMarkedPairGapDensity Spt i a) := by
  ext S hS
  let H : ℂ × ℂ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hH : Measurable H := measurable_const.indicator hS
  rw [← lintegral_indicator_one (μ := bandRowPairGapMeasure Spt a) hS,
    ← lintegral_indicator_one (μ := ((volume : Measure ℂ).prod volume).withDensity
      (bandMarkedPairGapDensity Spt i a)) hS]
  change (∫⁻ p, H p ∂bandRowPairGapMeasure Spt a)=
    ∫⁻ p, H p ∂((volume : Measure ℂ).prod volume).withDensity (bandMarkedPairGapDensity Spt i a)
  rw [lintegral_bandRowPairGapMeasure_eq_regularCharts Spt hW hReg i a hH]
  simp_rw [lintegral_bandMarkedPair_regularChart_eq_density _ i a hH]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_bandMarkedPairGapDensity Spt i a) hH]
  change (∑ q : BandAdmissiblePairPivots Spt W, ∫⁻ p, bandMarkedPairChartDensity q.val i a p*H p)=
    ∫⁻ p, (∑ q : BandAdmissiblePairPivots Spt W, bandMarkedPairChartDensity q.val i a p)*H p
  simp_rw [Finset.sum_mul]
  exact (lintegral_finsetSum _ (fun q _ ↦ (measurable_bandMarkedPairChartDensity q.val i a).mul hH)).symm

end NHBandPoisson
