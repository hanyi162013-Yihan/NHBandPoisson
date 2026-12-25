module

public import NHBandPoisson.RecenteredOneCutAgreement
public import NHBandPoisson.SeparatedPoissonGridCountVariation
public import NHBandPoisson.RingOpenPoissonJointMatching

/-! Under the exact one-cut coupling the two grid-count vectors agree
with high probability at every fixed finite collection of moving centers. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

def pairedCenterIndices {C : Type*} (E : Finset C) : Finset (C×Bool) :=
  E.product Finset.univ

def pairedCenterIndex {C : Type*} {E : Finset C} (p : pairedCenterIndices E) : E :=
  ⟨p.val.1,(Finset.mem_product.mp p.property).1⟩

universe u

set_option maxHeartbeats 2200000 in
theorem eventually_recenteredOneCut_diskGridCounts_variation
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} matrixLaw)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {C : Type u} (a : ℕ → C → ℂ) (R : ℕ → ℝ) (hR : ∀ n,0≤R n) (hA : ∀ n c,‖a n c‖≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0))
    (hSep : ∀ c c',c≠c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ)
    (E : Finset C) (k m : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ S : Set ((c : pairedCenterIndices E) → Fin (m*m) → ℕ),
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      let v (c : C) := z n+a n c/(s:ℂ)
      |((matrixLaw (W n) (L n)).map (fun A (c : pairedCenterIndices E) i ↦
        scaledBandWindowCount s (v c.val.1) (diskGridCell k m i) (cutPairView A c.val.2))).real S-
        ((independentPlanarPoissonSampleLaw C).map (fun q (c : pairedCenterIndices E) ↦
          PlanarPoissonSample.diskGridCount k m (q c.val.1))).real S|≤ε := by
  classical
  let J := Fin (m*m)
  let B := diskGridCell k m
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let v (n : ℕ) (c : C) := z n+a n c/(s n:ℂ)
  let M n := matrixLaw (W n) (L n)
  let ν := independentPlanarPoissonSampleLaw C
  let f (n : ℕ) (A : BandMatrix (W n) (L n)) (c : E) (j : J) := scaledBandWindowCount (s n) (v n c.val) (B j) A
  let p (n : ℕ) (A : BandMatrix (W n) (L n)) (c : pairedCenterIndices E) (j : J) :=
    scaledBandWindowCount (s n) (v n c.val.1) (B j) (cutPairView A c.val.2)
  let g (q : C → PlanarPoissonSample.State) (c : E) := PlanarPoissonSample.diskGridCount k m (q c.val)
  let repeatLabels (y : E → J → ℕ) (c : pairedCenterIndices E) := y (pairedCenterIndex c)
  have hRepeat : Measurable repeatLabels := Measurable.of_discrete
  have hf n : Measurable (f n) := Measurable.of_eval fun c ↦ Measurable.of_eval fun j ↦
    measurable_scaledBandWindowCount (s n) (v n c.val) (measurableSet_diskGridCell k m j)
  have hp n : Measurable (p n) := Measurable.of_eval fun c ↦ Measurable.of_eval fun j ↦
    (measurable_scaledBandWindowCount (s n) (v n c.val.1) (measurableSet_diskGridCell k m j)).comp
      (measurable_cutPairView _ _ c.val.2)
  have hg : Measurable g := Measurable.of_eval fun c ↦
    (PlanarPoissonSample.measurable_diskGridCount k m).comp (measurable_pi_apply c.val)
  let Bad (n : ℕ) (c : E) := {A | ∃ j, f n A c j≠f n (cutPeriodicWrap A) c j}
  let D n := ⋃ c,Bad n c
  have hBad (c : E) : Tendsto (fun n ↦ (M n).real (Bad n c)) atTop (𝓝 0) :=
    tendsto_cutPairRecenteredWindowDisagreement_zero hLower hδ hδ' W L hW hL hN hScale (fun n ↦ a n c.val)
      R hR (fun n ↦ hA n c.val) hGrowth z hz (measurableSet_diskGridCell k m)
      (fun j ↦ isBounded_ball.subset (diskGridCell_subset_ball k m j))
  have hD : Tendsto (fun n ↦ (M n).real (D n)) atTop (𝓝 0) := by
    have hSum := tendsto_finsetSum Finset.univ (fun c _ ↦ hBad c)
    simp only [Finset.sum_const_zero] at hSum
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_iUnion_fintype_le (Bad n)) hSum
  obtain ⟨ρ,hρ,hν⟩ := hLower δ hδ hδ'
  have hνz n := hρ.trans_le (hν (W n) (hW n) (z n) (hz n))
  have hTV := eventually_recenteredBand_diskGridCounts_variation hCount hδ hδ' W L hW hL hN hScale
    a R hR hA hGrowth hSep z hz hνz E k m (show 0<ε/2 by positivity)
  filter_upwards [hTV,(tendsto_order.mp hD).2 (ε/2) (by positivity)] with n hn hSmall
  intro S s' v'
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hAgree (A : BandMatrix (W n) (L n)) (hA : A∉D n) : p n A = (repeatLabels ∘ f n) A := by
    funext c j
    let d := pairedCenterIndex c
    have he : f n A d j=f n (cutPeriodicWrap A) d j := by
      by_contra h
      exact hA (mem_iUnion.mpr ⟨d,⟨j,h⟩⟩)
    change scaledBandWindowCount (s n) (v n d.val) (B j) (cutPairView A c.val.2)=f n A d j
    cases c.val.2
    · rfl
    · exact he.symm
  have hA' : |((M n).map (p n)).real S-((M n).map (repeatLabels ∘ f n)).real S|≤(M n).real (D n) :=
    abs_measureReal_map_sub_le_of_agree_outside (M n) (hp n) (hRepeat.comp (hf n)) hS hAgree
  have hB' : |((M n).map (repeatLabels ∘ f n)).real S-(ν.map (repeatLabels ∘ g)).real S|≤ε/2 := by
    rw [← Measure.map_map hRepeat (hf n),← Measure.map_map hRepeat hg,measureReal_def,measureReal_def,
      Measure.map_apply hRepeat hS,Measure.map_apply hRepeat hS]
    exact hn (repeatLabels ⁻¹' S)
  change |((M n).map (p n)).real S-(ν.map (repeatLabels ∘ g)).real S|≤ε
  refine (abs_sub_le _ (((M n).map (repeatLabels ∘ f n)).real S) _).trans ((add_le_add hA' hB').trans ?_)
  linarith only [hSmall]

end NHBandPoisson
