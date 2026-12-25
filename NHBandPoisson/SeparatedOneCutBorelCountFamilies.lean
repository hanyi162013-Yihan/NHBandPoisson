module

public import NHBandPoisson.SeparatedOneCutGridCountVariation
public import NHBandPoisson.SeparatedBandGridAndBorelLabels

/-! Arbitrary bounded Borel count families at separated centers converge in
total variation on the original periodic and open-chain coupling. Both
views at a center use the same limiting Poisson sample. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

set_option maxHeartbeats 9500000 in
theorem eventually_recenteredOneCut_borelCountFamilies_variation
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} matrixLaw)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} (a : ℕ → C → ℂ) (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (E : Finset C) {J : Type} [Fintype J] {B : E → J → Set ℂ}
    (hB : ∀ c j, MeasurableSet (B c j)) (hBb : ∀ c j, Bornology.IsBounded (B c j))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : Set (pairedCenterIndices E → J → ℕ),
      let s := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      let v (c : C) := z n + a n c / (s : ℂ)
      |((matrixLaw (W n) (L n)).map (fun A (c : pairedCenterIndices E) j ↦
          scaledBandWindowCount s (v c.val.1) (B (pairedCenterIndex c) j) (cutPairView A c.val.2))).real S -
        ((independentPlanarPoissonSampleLaw C).map (fun p (c : pairedCenterIndices E) j ↦
          PlanarPoissonSample.borelWindowCount (B (pairedCenterIndex c) j) (p c.val.1))).real S| ≤ ε := by
  classical
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let v n (c : C) := z n + a n c / (s n : ℂ)
  let M n := matrixLaw (W n) (L n)
  let ν := independentPlanarPoissonSampleLaw C
  let f n (A : BandMatrix (W n) (L n)) (c : E) j := scaledBandWindowCount (s n) (v n c.val) (B c j) A
  let p n (A : BandMatrix (W n) (L n)) (c : pairedCenterIndices E) j :=
    f n (cutPairView A c.val.2) (pairedCenterIndex c) j
  let g (q : C → PlanarPoissonSample.State) (c : E) j := PlanarPoissonSample.borelWindowCount (B c j) (q c.val)
  let T (x : E → J → ℕ) (c : pairedCenterIndices E) := x (pairedCenterIndex c)
  have hT : Measurable T := Measurable.of_discrete
  have hf n : Measurable (f n) := measurable_pi_iff.mpr fun c ↦ measurable_scaledBandWindowCountVector _ _ (hB c)
  have hp n : Measurable (p n) := measurable_pi_iff.mpr fun c ↦
    (measurable_scaledBandWindowCountVector _ _ (hB (pairedCenterIndex c))).comp
      (measurable_cutPairView _ _ c.val.2)
  have hg : Measurable g := measurable_pi_iff.mpr fun c ↦
    (PlanarPoissonSample.measurable_borelWindowCountVector (hB c)).comp (measurable_pi_apply c.val)
  let Bad n (c : E) := {A | ∃ j, f n A c j ≠ f n (cutPeriodicWrap A) c j}
  let D n := ⋃ c, Bad n c
  have hBad c : Tendsto (fun n ↦ (M n).real (Bad n c)) atTop (𝓝 0) :=
    tendsto_cutPairRecenteredWindowDisagreement_zero hLower hδ hδ' W L hW hL hN hScale (fun n ↦ a n c.val)
      R hR (fun n ↦ hA n c.val) hGrowth z hz (hB c) (hBb c)
  have hD : Tendsto (fun n ↦ (M n).real (D n)) atTop (𝓝 0) := by
    have hSum := tendsto_finsetSum Finset.univ (fun c _ ↦ hBad c)
    simp only [Finset.sum_const_zero] at hSum
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_iUnion_fintype_le (Bad n)) hSum
  obtain ⟨ρ, hρ, hDensity⟩ := hLower δ hδ hδ'
  have hν n := hρ.trans_le (hDensity (W n) (hW n) (z n) (hz n))
  have hBound : Bornology.IsBounded (⋃ c, ⋃ j, B c j) :=
    Bornology.isBounded_iUnion.mpr fun c ↦ Bornology.isBounded_iUnion.mpr (hBb c)
  obtain ⟨K, hK, hSub⟩ := hBound.subset_ball_lt 0 (0 : ℂ)
  have hBK c j : B c j ⊆ closedBall (0 : ℂ) K :=
    (subset_iUnion (B c) j).trans ((subset_iUnion (fun c ↦ ⋃ j, B c j) c).trans (hSub.trans ball_subset_closedBall))
  have hTV := eventually_recenteredBand_borelCountFamilies_variation hCount hδ hδ' W L hW hL hN hScale
    a R hR hA hGrowth hSep z hz hν E hK.le hB hBK (show 0 < ε / 2 by positivity)
  filter_upwards [hTV, (tendsto_order.mp hD).2 (ε / 2) (by positivity)] with n hn hSmall
  intro S s' v'
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hAgree (A : BandMatrix (W n) (L n)) (hOut : A ∉ D n) : p n A = (T ∘ f n) A := by
    funext c j
    let d := pairedCenterIndex c
    have he : f n A d j = f n (cutPeriodicWrap A) d j := by
      by_contra h
      exact hOut (mem_iUnion.mpr ⟨d, ⟨j, h⟩⟩)
    change f n (cutPairView A c.val.2) d j = f n A d j
    cases c.val.2
    · rfl
    · exact he.symm
  have hDiff : |((M n).map (p n)).real S - ((M n).map (T ∘ f n)).real S| ≤ (M n).real (D n) :=
    abs_measureReal_map_sub_le_of_agree_outside (M n) (hp n) (hT.comp (hf n)) hS hAgree
  have hLim : |((M n).map (T ∘ f n)).real S - (ν.map (T ∘ g)).real S| ≤ ε / 2 := by
    rw [← Measure.map_map hT (hf n), ← Measure.map_map hT hg, map_measureReal_apply hT hS, map_measureReal_apply hT hS]
    exact hn (T ⁻¹' S)
  change |((M n).map (p n)).real S - (ν.map (T ∘ g)).real S| ≤ ε
  exact (abs_sub_le _ (((M n).map (T ∘ f n)).real S) _).trans
    ((add_le_add hDiff hLim).trans (by linarith only [hSmall]))

set_option maxHeartbeats 8800000 in
theorem eventually_recenteredOneCut_gridAndBorelLabels_variation
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} matrixLaw)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} (a : ℕ → C → ℂ) (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (E : Finset C) (k m : ℕ) {J : Type} [Fintype J] {B : E → J → Set ℂ}
    (hB : ∀ c j, MeasurableSet (B c j)) (hBb : ∀ c j, Bornology.IsBounded (B c j))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : Set ((pairedCenterIndices E → Fin (m * m) → ℕ) × (pairedCenterIndices E → J → ℕ)),
      let s := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      let v (c : C) := z n + a n c / (s : ℂ)
      |((matrixLaw (W n) (L n)).map (fun A ↦
          ((fun (c : pairedCenterIndices E) j ↦ scaledBandWindowCount s (v c.val.1) (diskGridCell k m j)
              (cutPairView A c.val.2)),
            fun (c : pairedCenterIndices E) j ↦ scaledBandWindowCount s (v c.val.1) (B (pairedCenterIndex c) j)
              (cutPairView A c.val.2)))).real S -
        ((independentPlanarPoissonSampleLaw C).map (fun p ↦
          ((fun (c : pairedCenterIndices E) ↦ PlanarPoissonSample.diskGridCount k m (p c.val.1)),
            fun (c : pairedCenterIndices E) j ↦ PlanarPoissonSample.borelWindowCount (B (pairedCenterIndex c) j)
              (p c.val.1)))).real S| ≤ ε := by
  let I := Sum (Fin (m * m)) J
  let V (c : E) (i : I) := Sum.elim (diskGridCell k m) (B c) i
  have hV c i : MeasurableSet (V c i) := by
    cases i with
    | inl j => exact measurableSet_diskGridCell k m j
    | inr j => exact hB c j
  have hVb c i : Bornology.IsBounded (V c i) := by
    cases i with
    | inl j => exact isBounded_ball.subset (diskGridCell_subset_ball k m j)
    | inr j => exact hBb c j
  let T (f : pairedCenterIndices E → I → ℕ) :=
    (fun (c : pairedCenterIndices E) i ↦ f c (Sum.inl i), fun (c : pairedCenterIndices E) i ↦ f c (Sum.inr i))
  have hT : Measurable T := Measurable.of_discrete
  filter_upwards [eventually_recenteredOneCut_borelCountFamilies_variation hCount hLower hδ hδ' W L hW hL hN hScale
    a R hR hA hGrowth hSep z hz E hV hVb hε] with n hn S s v
  let F (A : BandMatrix (W n) (L n)) (c : pairedCenterIndices E) (i : I) :=
    scaledBandWindowCount s (v c.val.1) (V (pairedCenterIndex c) i) (cutPairView A c.val.2)
  let G (x : C → PlanarPoissonSample.State) (c : pairedCenterIndices E) (i : I) :=
    PlanarPoissonSample.borelWindowCount (V (pairedCenterIndex c) i) (x c.val.1)
  have hF : Measurable F := measurable_pi_iff.mpr fun c ↦
    (measurable_scaledBandWindowCountVector _ _ (hV (pairedCenterIndex c))).comp (measurable_cutPairView _ _ c.val.2)
  have hG : Measurable G := measurable_pi_iff.mpr fun c ↦
    (PlanarPoissonSample.measurable_borelWindowCountVector (hV (pairedCenterIndex c))).comp (measurable_pi_apply c.val.1)
  have hRead : T ∘ G = fun x ↦
      ((fun (c : pairedCenterIndices E) ↦ PlanarPoissonSample.diskGridCount k m (x c.val.1)),
        fun (c : pairedCenterIndices E) j ↦ PlanarPoissonSample.borelWindowCount (B (pairedCenterIndex c) j)
          (x c.val.1)) := by
    funext x
    refine Prod.ext ?_ rfl
    funext c i
    exact (PlanarPoissonSample.diskGridCount_eq_borelWindowCount k m (x c.val.1) i).symm
  rw [← hRead]
  change |((matrixLaw (W n) (L n)).map (T ∘ F)).real S -
    ((independentPlanarPoissonSampleLaw C).map (T ∘ G)).real S| ≤ ε
  rw [← Measure.map_map hT hF, ← Measure.map_map hT hG,
    map_measureReal_apply hT MeasurableSet.of_discrete, map_measureReal_apply hT MeasurableSet.of_discrete]
  exact hn (T ⁻¹' S)

end NHBandPoisson
