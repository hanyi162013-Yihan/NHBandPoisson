module

public import NHBandPoisson.SeparatedBandBorelCountFamilyVariation

/-! A single count vector can include a disk grid and arbitrary Borel
windows. Total variation convergence respects the two-part label. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

theorem PlanarPoissonSample.diskGridCount_eq_borelWindowCount
    (k m : ℕ) (x : PlanarPoissonSample.State) (j : Fin (m * m)) :
    PlanarPoissonSample.diskGridCount k m x j =
      PlanarPoissonSample.borelWindowCount (diskGridCell k m j) x := by
  unfold PlanarPoissonSample.diskGridCount
  rw [PlanarPoissonSample.configuration_boundedWindowState k measurableSet_ball Subset.rfl]
  change ⌊((PlanarPoissonSample.atoms x).restrict (ball (0 : ℂ) k) (diskGridCell k m j)).toReal⌋₊ =
    ⌊(PlanarPoissonSample.atoms x (diskGridCell k m j)).toReal⌋₊
  rw [Measure.restrict_apply (measurableSet_diskGridCell k m j), inter_eq_left.mpr (diskGridCell_subset_ball k m j)]

set_option maxHeartbeats 7900000 in
theorem eventually_recenteredBand_gridAndBorelLabels_variation
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)} (hLimit : BulkTranslatedBorelWindowCountVariation.{u} μ)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} (a : ℕ → C → ℂ) (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (hν : ∀ n, 0 < bulkMeanDensityLimit (W n) (z n))
    (E : Finset C) (k m : ℕ) {J : Type} [Fintype J] {B : E → J → Set ℂ}
    (hB : ∀ c j, MeasurableSet (B c j)) (hBb : ∀ c j, Bornology.IsBounded (B c j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : Set ((E → Fin (m * m) → ℕ) × (E → J → ℕ)),
      let s := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      let v (c : C) := z n + a n c / (s : ℂ)
      |((μ (W n) (L n)).map (fun A ↦
          ((fun (c : E) j ↦ scaledBandWindowCount s (v c.val) (diskGridCell k m j) A),
            fun (c : E) j ↦ scaledBandWindowCount s (v c.val) (B c j) A))).real S -
        ((independentPlanarPoissonSampleLaw C).map (fun p ↦
          ((fun (c : E) ↦ PlanarPoissonSample.diskGridCount k m (p c.val)),
            fun (c : E) j ↦ PlanarPoissonSample.borelWindowCount (B c j) (p c.val)))).real S| ≤ ε := by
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
  have hUB : Bornology.IsBounded (⋃ c, ⋃ i, V c i) :=
    Bornology.isBounded_iUnion.mpr fun c ↦ Bornology.isBounded_iUnion.mpr (hVb c)
  obtain ⟨K, hK, hSub⟩ := hUB.subset_ball_lt 0 (0 : ℂ)
  have hVK c i : V c i ⊆ closedBall (0 : ℂ) K :=
    (subset_iUnion (V c) i).trans ((subset_iUnion (fun c ↦ ⋃ i, V c i) c).trans (hSub.trans ball_subset_closedBall))
  let T (f : E → I → ℕ) := (fun (c : E) i ↦ f c (Sum.inl i), fun (c : E) i ↦ f c (Sum.inr i))
  have hT : Measurable T := Measurable.of_discrete
  filter_upwards [eventually_recenteredBand_borelCountFamilies_variation hLimit hδ hδ' W L hW hL hN hScale
    a R hR hA hGrowth hSep z hz hν E hK.le hV hVK hε] with n hn S s v
  let F (A : BandMatrix (W n) (L n)) (c : E) (i : I) := scaledBandWindowCount s (v c.val) (V c i) A
  let G (x : C → PlanarPoissonSample.State) (c : E) (i : I) := PlanarPoissonSample.borelWindowCount (V c i) (x c.val)
  have hF : Measurable F := measurable_pi_iff.mpr fun c ↦ measurable_scaledBandWindowCountVector _ _ (hV c)
  have hG : Measurable G := measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun i ↦
    (PlanarPoissonSample.measurable_borelWindowCount (hV c i)).comp (measurable_pi_apply c.val)
  have hRead : T ∘ G = fun x ↦
      ((fun (c : E) ↦ PlanarPoissonSample.diskGridCount k m (x c.val)),
        fun (c : E) j ↦ PlanarPoissonSample.borelWindowCount (B c j) (x c.val)) := by
    funext x
    refine Prod.ext ?_ rfl
    funext c i
    exact (PlanarPoissonSample.diskGridCount_eq_borelWindowCount k m (x c.val) i).symm
  rw [← hRead]
  change |((μ (W n) (L n)).map (T ∘ F)).real S -
    ((independentPlanarPoissonSampleLaw C).map (T ∘ G)).real S| ≤ ε
  rw [← Measure.map_map hT hF, ← Measure.map_map hT hG,
    map_measureReal_apply hT MeasurableSet.of_discrete, map_measureReal_apply hT MeasurableSet.of_discrete]
  exact hn (T ⁻¹' S)

end NHBandPoisson
