module

public import NHBandPoisson.RecenteredNativeCountAgreement

/-! Finite Borel count labels at the common and local-density scales
can be coupled to the same Poisson window labels, along with the
grids at the common scale. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

set_option maxHeartbeats 9000000 in
theorem eventually_recenteredOneCut_gridAndBothScaleBorelLabels_variation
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
    ∀ᶠ n in atTop, ∀ S : Set ((pairedCenterIndices E → Fin (m * m) → ℕ) ×
        ((pairedCenterIndices E → J → ℕ) × (pairedCenterIndices E → J → ℕ))),
      let s := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      let v (c : C) := z n + a n c / (s : ℂ)
      let t (c : C) := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v c))
      let U (u : C → ℝ) (A : BandMatrix (W n) (L n)) (c : pairedCenterIndices E) j :=
        scaledBandWindowCount (u c.val.1) (v c.val.1) (B (pairedCenterIndex c) j) (cutPairView A c.val.2)
      let V (p : C → PlanarPoissonSample.State) (c : pairedCenterIndices E) j :=
        PlanarPoissonSample.borelWindowCount (B (pairedCenterIndex c) j) (p c.val.1)
      |((matrixLaw (W n) (L n)).map (fun A ↦
          ((fun (c : pairedCenterIndices E) j ↦ scaledBandWindowCount s (v c.val.1) (diskGridCell k m j)
              (cutPairView A c.val.2)), (U (fun _ ↦ s) A, U t A)))).real S -
        ((independentPlanarPoissonSampleLaw C).map (fun p ↦
          ((fun (c : pairedCenterIndices E) ↦ PlanarPoissonSample.diskGridCount k m (p c.val.1)), (V p, V p)))).real S| ≤ ε := by
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let v n (c : C) := z n + a n c / (s n : ℂ)
  let t n (c : C) := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v n c))
  let Y := C → PlanarPoissonSample.State
  let M n := matrixLaw (W n) (L n)
  let ν := independentPlanarPoissonSampleLaw C
  let A n := BandMatrix (W n) (L n)
  let P := pairedCenterIndices E
  let U n (u : C → ℝ) (x : A n) (c : P) j :=
    scaledBandWindowCount (u c.val.1) (v n c.val.1) (B (pairedCenterIndex c) j) (cutPairView x c.val.2)
  let G n (x : A n) (c : P) j :=
    scaledBandWindowCount (s n) (v n c.val.1) (diskGridCell k m j) (cutPairView x c.val.2)
  let f n (x : A n) := (G n x, U n (fun _ ↦ s n) x)
  let p n (x : A n) := (G n x, (U n (fun _ ↦ s n) x, U n (t n) x))
  let g (x : Y) := ((fun (c : P) ↦ PlanarPoissonSample.diskGridCount k m (x c.val.1)),
    fun (c : P) j ↦ PlanarPoissonSample.borelWindowCount (B (pairedCenterIndex c) j) (x c.val.1))
  let T (x : (P → Fin (m * m) → ℕ) × (P → J → ℕ)) := (x.1, (x.2, x.2))
  have hT : Measurable T := Measurable.of_discrete
  have hU n u : Measurable (U n u) := measurable_pi_iff.mpr fun c ↦
    (measurable_scaledBandWindowCountVector _ _ (hB (pairedCenterIndex c))).comp (measurable_cutPairView _ _ c.val.2)
  have hG n : Measurable (G n) := measurable_pi_iff.mpr fun c ↦
    (measurable_scaledBandWindowCountVector _ _ (measurableSet_diskGridCell k m)).comp (measurable_cutPairView _ _ c.val.2)
  have hf n : Measurable (f n) := (hG n).prodMk (hU n (fun _ ↦ s n))
  have hp n : Measurable (p n) := (hG n).prodMk ((hU n (fun _ ↦ s n)).prodMk (hU n (t n)))
  have hg : Measurable g := (measurable_pi_iff.mpr fun c ↦
    (PlanarPoissonSample.measurable_diskGridCount k m).comp (measurable_pi_apply c.val.1)).prodMk
    (measurable_pi_iff.mpr fun c ↦ (PlanarPoissonSample.measurable_borelWindowCountVector
      (hB (pairedCenterIndex c))).comp (measurable_pi_apply c.val.1))
  let Bad n (i : P × J) := {x : A n | U n (fun _ ↦ s n) x i.1 i.2 ≠ U n (t n) x i.1 i.2}
  let D n := ⋃ i, Bad n i
  have hBad (i : P × J) : Tendsto (fun n ↦ (M n).real (Bad n i)) atTop (𝓝 0) :=
    tendsto_cutPairRecenteredNativeCountDisagreement_zero hLower hδ hδ' W L hW hL hN hScale
      (fun n ↦ a n i.1.val.1) R hR (fun n ↦ hA n i.1.val.1) hGrowth z hz
      (hB (pairedCenterIndex i.1) i.2) (hBb (pairedCenterIndex i.1) i.2) i.1.val.2
  have hD : Tendsto (fun n ↦ (M n).real (D n)) atTop (𝓝 0) := by
    have hSum := tendsto_finsetSum Finset.univ (fun i _ ↦ hBad i)
    simp only [Finset.sum_const_zero] at hSum
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_iUnion_fintype_le (Bad n)) hSum
  have hVar := eventually_recenteredOneCut_gridAndBorelLabels_variation hCount hLower hδ hδ'
    W L hW hL hN hScale a R hR hA hGrowth hSep z hz E k m hB hBb (show 0 < ε / 2 by positivity)
  filter_upwards [hVar, (tendsto_order.mp hD).2 (ε / 2) (by positivity)] with n hn hSmall
  intro S s' v' t' U' V'
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hAgree (x : A n) (hx : x ∉ D n) : p n x = (T ∘ f n) x := by
    change (G n x, (U n (fun _ ↦ s n) x, U n (t n) x)) =
      (G n x, (U n (fun _ ↦ s n) x, U n (fun _ ↦ s n) x))
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext c j
    change U n (t n) x c j = U n (fun _ ↦ s n) x c j
    by_contra h
    have hIn : x ∈ Bad n (c, j) := Ne.symm h
    exact hx (mem_iUnion.mpr ⟨(c, j), hIn⟩)
  have hDiff : |((M n).map (p n)).real S - ((M n).map (T ∘ f n)).real S| ≤ (M n).real (D n) :=
    abs_measureReal_map_sub_le_of_agree_outside (M n) (hp n) (hT.comp (hf n)) hS hAgree
  have hLim : |((M n).map (T ∘ f n)).real S - (ν.map (T ∘ g)).real S| ≤ ε / 2 := by
    rw [← Measure.map_map hT (hf n), ← Measure.map_map hT hg, map_measureReal_apply hT hS, map_measureReal_apply hT hS]
    exact hn (T ⁻¹' S)
  change |((M n).map (p n)).real S - (ν.map (T ∘ g)).real S| ≤ ε
  exact (abs_sub_le _ (((M n).map (T ∘ f n)).real S) _).trans
    ((add_le_add hDiff hLim).trans (by linarith only [hSmall]))

end NHBandPoisson
