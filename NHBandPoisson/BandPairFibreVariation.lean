module

public import NHBandPoisson.BandPairRawLineDensity
public import NHBandPoisson.GaussianHolomorphicSumVariation

/-! Variation at fixed gap for the unrestricted two-line fiber. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

theorem bandPairFibreWeight_variation_translatedDisk (hW : 0<W)
    (q : BandPairPivots Spt W) (i a : Site W ℓ) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) (hw : w i=1) (z g : ℂ) (b : BandPairFreeRows q)
    (P : BandMatrix W ℓ) (hP : ∀ i j, ¬Spt.adjacent i.1 j.1 → P i j=0)
    (hPv : P *ᵥ v=v) (hPw : P *ᵥ w=w)
    {R : ℝ} (hR : 0<R) (hScale : (3*(W:ℝ)*gaussianBandFrobeniusSq P)*R^2≤24)
    {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D (t : ℂ) := bandPairFibreWeight q i a v w (z+t) g (b+t • bandPairChartFreeRows q P)
    let E := ENNReal.ofReal (124*(‖ζ‖/R)*gaussianHolomorphicDiskScale R)*∫⁻ t in ball (0:ℂ) R,D t
    D ζ≤D 0+E ∧ D 0≤D ζ+E := by
  obtain ⟨α,f,hf,hEq⟩ := bandPairFibreWeight_exists_holomorphic_translation
    hW q i a v w h hw z g b P hP hPv hPw
  have hC : 0≤3*(W:ℝ)*gaussianBandFrobeniusSq P := by unfold gaussianBandFrobeniusSq; positivity
  dsimp only
  simp only [hEq]
  exact weighted_gaussianHolomorphicSum_variation f hf α hC hR hScale hζ

set_option maxHeartbeats 2300000 in
theorem bandMarkedPairRawLineDensity_variation (hW : 0<W)
    (q : BandPairPivots Spt W) (i a : Site W ℓ) (g : ℂ) (u : BandPairLineCoordinates i)
    (h : (bandPinnedPairLine i u.1,bandPinnedPairLine i u.2)∈bandPairChartDomain q)
    (z : ℂ) {R : ℝ} (hR : 0<R) (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4)
    {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let L (x : ℂ) := bandMarkedPairRawLineDensity q i a x g u
    let E := ENNReal.ofReal (124*(‖ζ‖/R)*gaussianHolomorphicDiskScale R)*∫⁻ x in ball z R,L x
    L (z+ζ)≤L z+E ∧ L z≤L (z+ζ)+E := by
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
  let C := ENNReal.ofReal (124*(‖ζ‖/R)*gaussianHolomorphicDiskScale R)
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
  have hLocal (b : Y) : F b ζ≤F b 0+C*(∫⁻ t,F b t ∂μ) ∧
      F b 0≤F b ζ+C*(∫⁻ t,F b t ∂μ) :=
    bandPairFibreWeight_variation_translatedDisk hW q i a v w h (bandPinnedPairLine_at_pin i u.2)
      z g b P hP hPv hPw hR hScale' hζ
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
  have hFη (η : ℂ) : Measurable (fun b ↦ F b η) := by
    change Measurable (Function.uncurry F ∘ fun b : Y ↦ (b,η))
    exact hF.comp measurable_prodMk_right
  have hI : Measurable (fun b ↦ ∫⁻ t,F b t ∂μ) := hF.lintegral_prod_right
  have hE : (∫⁻ b,C*(∫⁻ t,F b t ∂μ))=C*(∫⁻ x in ball z R,G x) := by
    rw [lintegral_const_mul _ hI,
      lintegral_lintegral_swap (μ := (volume : Measure Y)) (ν := μ) (f := F) hF.aemeasurable]
    simp_rw [hTranslate]
    rw [hBall]
  have h0 : (∫⁻ b,F b 0)=G z := by simpa only [add_zero] using hTranslate (0:ℂ)
  change G (z+ζ)≤G z+C*(∫⁻ x in ball z R,G x) ∧
    G z≤G (z+ζ)+C*(∫⁻ x in ball z R,G x)
  rw [← hTranslate ζ,← h0,← hE]
  constructor
  · exact (lintegral_mono (fun b ↦ (hLocal b).1)).trans_eq (lintegral_add_left (hFη 0) _)
  · exact (lintegral_mono (fun b ↦ (hLocal b).2)).trans_eq (lintegral_add_left (hFη ζ) _)

end NHBandPoisson
