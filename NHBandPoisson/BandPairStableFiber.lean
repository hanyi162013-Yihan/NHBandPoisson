module

public import NHBandPoisson.BandMarkedPairLineDensity
public import NHBandPoisson.BandPairFibreVariation

/-! Use the entire translating fiber on each section that contains any
regular configuration. Exceptional configurations have zero measure. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

def bandPairGoodSection (q : BandPairPivots Spt W) (i : Site W ℓ) :
    Set (ℂ × BandPairLineCoordinates i) :=
  {p | let v := bandPinnedPairLine i p.2.1
       let w := bandPinnedPairLine i p.2.2
       (v,w)∈bandPairChosenChart q ∧ p.1≠0 ∧ ∃ b,BandPairFibreRegular q v w p.1 b}

theorem measurableSet_bandPairGoodSection (q : BandPairPivots Spt W) (i : Site W ℓ) :
    MeasurableSet (bandPairGoodSection q i) := by
  let X := ℂ × BandPairLineCoordinates i
  let Y := ℂ × BandPairFreeRows q
  let T (p : X × Y) := (bandPairGapCoordinates q i).symm ((p.2.1,p.1.1),(p.1.2,p.2.2))
  let S := bandPairChartRegularDomain q i
  let F (p : X × Y) := S.indicator (fun _ ↦ (1:ℝ≥0∞)) (T p)
  have hT : Measurable T := (bandPairGapCoordinates q i).symm.measurable.comp
    ((measurable_snd.fst.prodMk measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
  have hF : Measurable F :=
    (measurable_const.indicator (measurableSet_bandPairChartRegularDomain q i)).comp hT
  let M (p : X) := ∫⁻ b : Y,F (p,b)
  have hM : Measurable M := hF.lintegral_prod_right'
  have he : bandPairGoodSection q i={p : X | M p≠0} := by
    ext p
    let v := bandPinnedPairLine i p.2.1
    let w := bandPinnedPairLine i p.2.2
    have hMem (b : Y) : T (p,b)∈S ↔ (v,w)∈bandPairChosenChart q ∧ p.1≠0 ∧
        BandPairFibreRegular q v w p.1 b :=
      mem_bandPairChartRegularDomain_gapCoordinates_iff q i b.1 p.1 p.2 b.2
    change ((v,w)∈bandPairChosenChart q ∧ p.1≠0 ∧ ∃ b,BandPairFibreRegular q v w p.1 b) ↔ M p≠0
    constructor
    · rintro ⟨hv,hg,hX⟩
      have hAe := ae_bandPairFibreRegular_of_exists q v w hv.1 p.1 hX
      have hInt : M p=volume (Set.univ : Set Y) := by
        calc
          M p = ∫⁻ _b : Y,1 := by
            apply lintegral_congr_ae
            filter_upwards [hAe] with b hb
            exact indicator_of_mem ((hMem b).mpr ⟨hv,hg,hb⟩) _
          _ = _ := by simp
      rw [hInt]
      exact Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure Y))
    · intro h
      by_contra! hn
      have hZ (b : Y) : F (p,b)=0 := by
        have hb : T (p,b)∉S := fun hb ↦ by
          obtain ⟨hv,hg,hb'⟩ := (hMem b).mp hb
          exact hn hv hg b hb'
        exact indicator_of_notMem hb _
      apply h
      unfold M
      simp_rw [hZ,lintegral_zero]
  rw [he]
  exact (measurableSet_eq_fun hM measurable_const).compl

noncomputable def bandPairStableFibreWeight (q : BandPairPivots Spt W) (i a : Site W ℓ)
    (p : (ℂ × ℂ) × BandPairOtherCoordinates q i) : ℝ≥0∞ :=
  (bandPairGoodSection q i).indicator (fun _ ↦ bandPairFibreWeight q i a
    (bandPinnedPairLine i p.2.1.1) (bandPinnedPairLine i p.2.1.2) p.1.1 p.1.2 p.2.2) (p.1.2,p.2.1)

theorem measurable_bandPairStableFibreWeight (q : BandPairPivots Spt W) (i a : Site W ℓ) :
    Measurable (bandPairStableFibreWeight q i a) := by
  let T := (bandPairGapCoordinates q i).symm
  let E (p : (ℂ × ℂ) × BandPairOtherCoordinates q i) := (p.1.2,p.2.1)
  have hE : Measurable E := measurable_fst.snd.prodMk measurable_snd.fst
  have hW : Measurable (bandMarkedPairChartWeight q i a ∘ T) :=
    (measurable_bandMarkedPairChartWeight q i a).comp T.measurable
  have hF : bandPairStableFibreWeight q i a =
      (E ⁻¹' bandPairGoodSection q i).indicator (bandMarkedPairChartWeight q i a ∘ T) := by
    funext p
    obtain ⟨⟨z,g⟩,u,b⟩ := p
    by_cases h : (g,u)∈bandPairGoodSection q i
    · rw [bandPairStableFibreWeight,indicator_of_mem h,
        indicator_of_mem (show ((z,g),(u,b))∈E ⁻¹' bandPairGoodSection q i from h)]
      exact (bandMarkedPairChartWeight_gapCoordinates_symm q i a z g u b).symm
    · rw [bandPairStableFibreWeight,indicator_of_notMem h,
        indicator_of_notMem (show ((z,g),(u,b))∉E ⁻¹' bandPairGoodSection q i from h)]
  rw [hF]
  exact hW.indicator ((measurableSet_bandPairGoodSection q i).preimage hE)

noncomputable def bandMarkedPairStableLineDensity (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (p : (ℂ × ℂ) × BandPairLineCoordinates i) : ℝ≥0∞ :=
  ∫⁻ b : BandPairFreeRows q, bandPairStableFibreWeight q i a (p.1,(p.2,b))

theorem measurable_bandMarkedPairStableLineDensity (q : BandPairPivots Spt W) (i a : Site W ℓ) :
    Measurable (bandMarkedPairStableLineDensity q i a) := by
  let T (p : ((ℂ × ℂ) × BandPairLineCoordinates i) × BandPairFreeRows q) := (p.1.1,(p.1.2,p.2))
  have hT : Measurable T := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact ((measurable_bandPairStableFibreWeight q i a).comp hT).lintegral_prod_right'

theorem bandMarkedPairStableLineDensity_eq_raw (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (z g : ℂ) (u : BandPairLineCoordinates i) (h : (g,u)∈bandPairGoodSection q i) :
    bandMarkedPairStableLineDensity q i a ((z,g),u) = bandMarkedPairRawLineDensity q i a z g u := by
  unfold bandMarkedPairStableLineDensity bandMarkedPairRawLineDensity
  apply lintegral_congr
  intro b
  exact indicator_of_mem h _

theorem bandMarkedPairStableLineDensity_eq_zero (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (z g : ℂ) (u : BandPairLineCoordinates i) (h : (g,u)∉bandPairGoodSection q i) :
    bandMarkedPairStableLineDensity q i a ((z,g),u)=0 := by
  unfold bandMarkedPairStableLineDensity
  rw [← lintegral_zero]
  exact lintegral_congr (fun b ↦ indicator_of_notMem h _)

theorem ae_bandMarkedPairStableLineDensity_eq (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (g : ℂ) (u : BandPairLineCoordinates i) :
    ∀ᵐ z : ℂ ∂volume, bandMarkedPairStableLineDensity q i a ((z,g),u)=bandMarkedPairLineDensity q i a z g u := by
  let Y := BandPairFreeRows q
  let v := bandPinnedPairLine i u.1
  let w := bandPinnedPairLine i u.2
  let E := bandPairGapCoordinates q i
  let S := bandPairChartRegularDomain q i
  have hMem (z : ℂ) (b : Y) :
      E.symm ((z,g),(u,b))∈S ↔ (v,w)∈bandPairChosenChart q ∧ g≠0 ∧ BandPairFibreRegular q v w g (z,b) :=
    mem_bandPairChartRegularDomain_gapCoordinates_iff q i z g u b
  by_cases h : (g,u)∈bandPairGoodSection q i
  · have hGood := h
    obtain ⟨hC,hg,hR⟩ := hGood
    have hAe : ∀ᵐ p : ℂ × Y ∂volume,
        bandPairStableFibreWeight q i a ((p.1,g),(u,p.2)) =
          bandMarkedPairRestrictedFibreWeight q i a ((p.1,g),(u,p.2)) := by
      filter_upwards [ae_bandPairFibreRegular_of_exists q v w hC.1 g hR] with p hp
      have hS := (hMem p.1 p.2).mpr ⟨hC,hg,hp⟩
      rw [bandPairStableFibreWeight,indicator_of_mem h,bandMarkedPairRestrictedFibreWeight,indicator_of_mem hS]
      exact (bandMarkedPairChartWeight_gapCoordinates_symm q i a p.1 g u p.2).symm
    filter_upwards [Measure.ae_ae_of_ae_prod hAe] with z hz
    exact lintegral_congr_ae hz
  · apply ae_of_all
    intro z
    rw [bandMarkedPairStableLineDensity_eq_zero q i a z g u h,bandMarkedPairLineDensity,← lintegral_zero]
    apply lintegral_congr
    intro b
    refine (indicator_of_notMem ?_ _).symm
    intro hb
    obtain ⟨hv,hg,hR⟩ := (hMem z b).mp hb
    exact h ⟨hv,hg,⟨(z,b),hR⟩⟩

end NHBandPoisson
