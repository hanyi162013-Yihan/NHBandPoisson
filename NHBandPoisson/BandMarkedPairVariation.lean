module

public import NHBandPoisson.BandPairStableDensity

/-! Local variation of the marked pair density at fixed gap on the
ordinary chain. The representative retains its joint density identity. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

theorem bandMarkedPairStableLineDensity_variation (hW : 0<W) (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (z g : ℂ) (u : BandPairLineCoordinates i)
    {R : ℝ} (hR : 0<R) (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D (x : ℂ) := bandMarkedPairStableLineDensity q i a ((x,g),u)
    let A := ∫⁻ x in ball z R,D x
    let C := gaussianHolomorphicDiskScale R
    let E := ENNReal.ofReal (124*(‖ζ‖/R)*C)*A
    D z≤ENNReal.ofReal C*A ∧ D (z+ζ)≤D z+E ∧ D z≤D (z+ζ)+E := by
  dsimp only
  by_cases h : (g,u)∈bandPairGoodSection q i
  · have hp := (show (bandPinnedPairLine i u.1,bandPinnedPairLine i u.2)∈bandPairChosenChart q ∧
        g≠0 ∧ ∃ b,BandPairFibreRegular q (bandPinnedPairLine i u.1) (bandPinnedPairLine i u.2) g b from h).1.1
    simp_rw [bandMarkedPairStableLineDensity_eq_raw q i a _ g u h]
    exact ⟨bandMarkedPairRawLineDensity_le_diskAverage hW q i a g u hp z hR hScale,
      bandMarkedPairRawLineDensity_variation hW q i a g u hp z hR hScale hζ⟩
  · simp_rw [bandMarkedPairStableLineDensity_eq_zero q i a _ g u h,lintegral_zero,mul_zero,add_zero]
    exact ⟨le_rfl,le_rfl,le_rfl⟩

private theorem lintegral_disk_variation_of_pointwise {U : Type*} [MeasurableSpace U]
    (ν : Measure U) [SFinite ν] (D : ℂ → U → ℝ≥0∞) (hD : Measurable (Function.uncurry D))
    (z ζ : ℂ) (R : ℝ) (C E : ℝ≥0∞)
    (h : ∀ u, let A := ∫⁻ x in ball z R,D x u
      D z u≤C*A ∧ D (z+ζ) u≤D z u+E*A ∧ D z u≤D (z+ζ) u+E*A) :
    let f (x : ℂ) := ∫⁻ u,D x u ∂ν
    let A := ∫⁻ x in ball z R,f x
    f z≤C*A ∧ f (z+ζ)≤f z+E*A ∧ f z≤f (z+ζ)+E*A := by
  let A (u : U) := ∫⁻ x in ball z R,D x u
  let f (x : ℂ) := ∫⁻ u,D x u ∂ν
  let μ := (volume : Measure ℂ).restrict (ball z R)
  have hX (x : ℂ) : Measurable (D x) := hD.comp measurable_prodMk_left
  have hFlip : Measurable (fun p : U × ℂ ↦ D p.2 p.1) := hD.comp measurable_swap
  have hA : Measurable A := hFlip.lintegral_prod_right' (ν := μ)
  have hEq (c : ℝ≥0∞) : (∫⁻ u,c*A u ∂ν)=c*(∫⁻ x,f x ∂μ) := by
    rw [lintegral_const_mul _ hA]
    congr 1
    exact (lintegral_lintegral_swap (μ := μ) (ν := ν) (f := D) hD.aemeasurable).symm
  constructor
  · change f z≤C*(∫⁻ x,f x ∂μ)
    rw [← hEq C]
    exact lintegral_mono fun u ↦ (h u).1
  · constructor
    · change f (z+ζ)≤f z+E*(∫⁻ x,f x ∂μ)
      rw [← hEq E,show f z = _ from rfl,← lintegral_add_left (hX z)]
      exact lintegral_mono fun u ↦ (h u).2.1
    · change f z≤f (z+ζ)+E*(∫⁻ x,f x ∂μ)
      rw [← hEq E,show f (z+ζ) = _ from rfl,← lintegral_add_left (hX (z+ζ))]
      exact lintegral_mono fun u ↦ (h u).2.2

set_option maxHeartbeats 1500000 in
theorem bandMarkedPairStableChartDensity_variation (hW : 0<W) (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (z g : ℂ) {R : ℝ} (hR : 0<R)
    (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D (x : ℂ) := bandMarkedPairStableChartDensity q i a (x,g)
    let A := ∫⁻ x in ball z R,D x
    let C := gaussianHolomorphicDiskScale R
    let E := ENNReal.ofReal (124*(‖ζ‖/R)*C)*A
    D z≤ENNReal.ofReal C*A ∧ D (z+ζ)≤D z+E ∧ D z≤D (z+ζ)+E := by
  let U := BandPairLineCoordinates i
  let D (x : ℂ) (u : U) := bandMarkedPairStableLineDensity q i a ((x,g),u)
  let T (p : ℂ × U) := ((p.1,g),p.2)
  have hT : Measurable T := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hD : Measurable (Function.uncurry D) :=
    (measurable_bandMarkedPairStableLineDensity q i a).comp hT
  exact lintegral_disk_variation_of_pointwise volume D hD z ζ R
    (ENNReal.ofReal (gaussianHolomorphicDiskScale R))
    (ENNReal.ofReal (124*(‖ζ‖/R)*gaussianHolomorphicDiskScale R))
    (fun u ↦ bandMarkedPairStableLineDensity_variation hW q i a z g u hR hScale hζ)

theorem bandMarkedPairStableGapDensity_variation (Spt : BandPairSupport ℓ) (hW : 0<W)
    (i a : Site W ℓ) (z g : ℂ) {R : ℝ} (hR : 0<R)
    (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D (x : ℂ) := bandMarkedPairStableGapDensity Spt i a (x,g)
    let A := ∫⁻ x in ball z R,D x
    let C := gaussianHolomorphicDiskScale R
    let E := ENNReal.ofReal (124*(‖ζ‖/R)*C)*A
    D z≤ENNReal.ofReal C*A ∧ D (z+ζ)≤D z+E ∧ D z≤D (z+ζ)+E := by
  let J := BandAdmissiblePairPivots Spt W
  let D (q : J) (x : ℂ) := bandMarkedPairStableChartDensity q.val i a (x,g)
  let A (q : J) := ∫⁻ x in ball z R,D q x
  let C := ENNReal.ofReal (gaussianHolomorphicDiskScale R)
  let E := ENNReal.ofReal (124*(‖ζ‖/R)*gaussianHolomorphicDiskScale R)
  have hD (q : J) : Measurable (D q) :=
    (measurable_bandMarkedPairStableChartDensity q.val i a).comp measurable_prodMk_right
  have hQ (q : J) : D q z≤C*A q ∧ D q (z+ζ)≤D q z+E*A q ∧ D q z≤D q (z+ζ)+E*A q :=
    bandMarkedPairStableChartDensity_variation hW q.val i a z g hR hScale hζ
  have hA : (∫⁻ x in ball z R,∑ q,D q x)=∑ q,A q := lintegral_finsetSum _ (fun q _ ↦ hD q)
  change (∑ q,D q z)≤C*(∫⁻ x in ball z R,∑ q,D q x) ∧
    (∑ q,D q (z+ζ))≤(∑ q,D q z)+E*(∫⁻ x in ball z R,∑ q,D q x) ∧
    (∑ q,D q z)≤(∑ q,D q (z+ζ))+E*(∫⁻ x in ball z R,∑ q,D q x)
  rw [hA]
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun q _ ↦ (hQ q).1,
    (Finset.sum_le_sum fun q _ ↦ (hQ q).2.1).trans_eq Finset.sum_add_distrib,
    (Finset.sum_le_sum fun q _ ↦ (hQ q).2.2).trans_eq Finset.sum_add_distrib⟩

end NHBandPoisson
