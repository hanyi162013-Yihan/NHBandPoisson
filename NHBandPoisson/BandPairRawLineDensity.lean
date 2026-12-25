module

public import NHBandPoisson.BandMarkedPairFibreCoordinates

/-! The line density and its disk average bound obtained by integrating
over the free fibre entries. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Filter Set Metric
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

noncomputable def bandMarkedPairRawLineDensity (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (z g : ℂ) (u : BandPairLineCoordinates i) : ℝ≥0∞ :=
  ∫⁻ b : BandPairFreeRows q, bandPairFibreWeight q i a
    (bandPinnedPairLine i u.1) (bandPinnedPairLine i u.2) z g b

theorem measurable_bandPairFibreWeight_center_free (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (g : ℂ) (u : BandPairLineCoordinates i) :
    Measurable (fun p : ℂ × BandPairFreeRows q ↦ bandPairFibreWeight q i a
      (bandPinnedPairLine i u.1) (bandPinnedPairLine i u.2) p.1 g p.2) := by
  let E := bandPairGapCoordinates q i
  let D (p : ℂ × BandPairFreeRows q) := ((p.1,g),(u,p.2))
  have hD : Measurable D := (measurable_fst.prodMk measurable_const).prodMk
    (measurable_const.prodMk measurable_snd)
  simp_rw [← bandMarkedPairChartWeight_gapCoordinates_symm q i a _ g u]
  change Measurable (bandMarkedPairChartWeight q i a ∘ (E.symm ∘ D))
  exact (measurable_bandMarkedPairChartWeight q i a).comp (E.symm.measurable.comp hD)

set_option maxHeartbeats 2300000 in
theorem bandMarkedPairRawLineDensity_le_diskAverage (hW : 0<W)
    (q : BandPairPivots Spt W) (i a : Site W ℓ) (g : ℂ) (u : BandPairLineCoordinates i)
    (h : (bandPinnedPairLine i u.1,bandPinnedPairLine i u.2)∈bandPairChartDomain q)
    (z : ℂ) {R : ℝ} (hR : 0<R) (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) :
    bandMarkedPairRawLineDensity q i a z g u≤
      ENNReal.ofReal (gaussianHolomorphicDiskScale R)*
        ∫⁻ x in ball z R, bandMarkedPairRawLineDensity q i a x g u := by
  let v := bandPinnedPairLine i u.1
  let w := bandPinnedPairLine i u.2
  obtain ⟨P,hP,hPv,hPw,hNorm⟩ := exists_supportedPairTranslation_gaussianCost
    Spt.adjacent Spt.diagonal v w
  let Y := BandPairFreeRows q
  let μ := (volume : Measure ℂ).restrict (ball (0:ℂ) R)
  let p := bandPairChartFreeRows q P
  let K (x : ℂ) (b : Y) := bandPairFibreWeight q i a v w x g b
  let F (b : Y) (ζ : ℂ) := K (z+ζ) (b+ζ • p)
  let G (x : ℂ) := ∫⁻ b, K x b
  let C := ENNReal.ofReal (gaussianHolomorphicDiskScale R)
  have hK : Measurable (Function.uncurry K) :=
    measurable_bandPairFibreWeight_center_free q i a g u
  have hG : Measurable G := hK.lintegral_prod_right
  let T (y : Y × ℂ) : ℂ × Y := (z+y.2,y.1+y.2 • p)
  have hT : Measurable T :=
    (measurable_const.add measurable_snd).prodMk
      (measurable_fst.add (measurable_snd.smul measurable_const))
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (Function.uncurry K ∘ T)
    exact hK.comp hT
  have hScale' : (3*(W:ℝ)*gaussianBandFrobeniusSq P)*R^2≤24 := by
    apply (mul_le_mul_of_nonneg_right hNorm (sq_nonneg R)).trans
    nlinarith only [hScale]
  have hLocal (b : Y) : K z b≤C*∫⁻ ζ, F b ζ ∂μ :=
    bandPairFibreWeight_zero_le_translatedDisk hW q i a v w h (bandPinnedPairLine_at_pin i u.2)
      z g b P hP hPv hPw hR hScale'
  have hTranslate (ζ : ℂ) : (∫⁻ b, F b ζ)=G (z+ζ) := by
    let f := K (z+ζ)
    have hf : Measurable f := by
      change Measurable (Function.uncurry K ∘ fun b : Y ↦ (z+ζ,b))
      exact hK.comp measurable_prodMk_left
    exact (measurePreserving_add_right (volume : Measure Y) (ζ • p)).lintegral_comp hf
  have hBall : (∫⁻ ζ, G (z+ζ) ∂μ)=∫⁻ x in ball z R, G x := by
    let U := ball z R
    let V := ball (0:ℂ) R
    let L (x : ℂ) := z+x
    have hL : MeasurePreserving L volume volume := measurePreserving_add_left volume z
    have hU : MeasurableSet U := measurableSet_ball
    have hV : MeasurableSet V := measurableSet_ball
    have hMem (x : ℂ) : L x∈U ↔ x∈V := by
      simp only [L,U,V,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero]
    calc
      (∫⁻ ζ, G (z+ζ) ∂μ) = ∫⁻ ζ, U.indicator G (L ζ) := by
        rw [← lintegral_indicator hV]
        apply lintegral_congr
        intro ζ
        by_cases h : ζ∈V
        · rw [indicator_of_mem h,indicator_of_mem ((hMem ζ).mpr h)]
        · rw [indicator_of_notMem h,indicator_of_notMem (fun h' ↦ h ((hMem ζ).mp h'))]
      _ = ∫⁻ x, U.indicator G x := hL.lintegral_comp (hG.indicator hU)
      _ = _ := lintegral_indicator hU _
  change (∫⁻ b, K z b)≤C*(∫⁻ x in ball z R, G x)
  refine (lintegral_mono hLocal).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (μ := (volume : Measure Y)) (ν := μ) (f := F) hF.aemeasurable]
  simp_rw [hTranslate]
  rw [hBall]

end NHBandPoisson
