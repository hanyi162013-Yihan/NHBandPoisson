module

public import NHBandPoisson.MovingClusteredConditionalNearestGapLimit
public import NHBandPoisson.PoissonNearestConditionalGapWeakLimit

/-! The single-anchor matrix readout at a fixed positive real
unfolded displacement, in either boundary condition. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def bandNearestPairAtUnfoldedSeparation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (view : Bool) (A : BandMatrix W L) : ℂ × ℂ :=
  (rankedUnfoldedBandSpectrum s z (cutPairView A view) 0,
    rankedUnfoldedBandSpectrum s (z + (r : ℂ)/(s : ℂ)) (cutPairView A view) 0 + (r : ℂ))

theorem measurable_bandNearestPairAtUnfoldedSeparation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (view : Bool) :
    Measurable (bandNearestPairAtUnfoldedSeparation (W := W) (L := L) s z r view) := by
  have h (w : ℂ) : Measurable (fun A : BandMatrix W L ↦ rankedUnfoldedBandSpectrum s w (cutPairView A view) 0) :=
    ((measurable_pi_apply 0).comp (measurable_rankedUnfoldedBandSpectrum s w)).comp
      (measurable_cutPairView W L view)
  exact (h z).prodMk ((h _).add_const (r : ℂ))

def bandDistinctNearestPairEvent {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (view : Bool) : Set (BandMatrix W L) :=
  {A | (bandNearestPairAtUnfoldedSeparation s z r view A).1 ≠
    (bandNearestPairAtUnfoldedSeparation s z r view A).2}

def bandConditionalNearestPairGapProbability {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (view : Bool) :
    ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  conditionedObservationLaw (matrixLaw W L)
    ((PlanarPoissonSample.measurable_nearestPairGapCoordinates r).comp
      (measurable_bandNearestPairAtUnfoldedSeparation (W := W) (L := L) s z r view))
    (bandDistinctNearestPairEvent s z r view)

set_option maxHeartbeats 16000000 in
theorem tendsto_bandConditionalNearestPairGapProbability
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r) (view : Bool) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (bandDistinctNearestPairEvent (s n) (z n) r view)) atTop
      (𝓝 (PlanarPoissonSample.nearestAtomDistanceDisagreement r)) ∧
    (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandDistinctNearestPairEvent (s n) (z n) r view)) ∧
    Tendsto (fun n ↦ bandConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) r view)
      atTop (𝓝 (PlanarPoissonSample.conditionalNearestPairGapProbability r)) := by
  intro s
  let a (_ : ℕ) (_ : Unit) := (0 : ℂ)
  let R (_ : ℕ) := (0 : ℝ)
  let d (_ : Unit) (j : Bool) : ℂ := if j then (r : ℂ) else 0
  let e (_ : ℕ) := d
  have hR (n : ℕ) : 0 ≤ R n := le_rfl
  have hA (n : ℕ) (c : Unit) : ‖a n c‖ ≤ R n := by simp [a, R]
  have hs₁ : Tendsto (fun n ↦ Real.sqrt (poissonBandwidthRatio (W n) (W n*L n))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hScale
    change Tendsto (fun n ↦ Real.sqrt (poissonBandwidthRatio (W n) (W n*L n))) atTop (𝓝 (Real.sqrt 0)) at h
    simpa only [Real.sqrt_zero] using h
  have hs₂ : Tendsto (fun n ↦ Real.sqrt (Real.sqrt (poissonBandwidthRatio (W n) (W n*L n)))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hs₁
    change Tendsto (fun n ↦ Real.sqrt (Real.sqrt (poissonBandwidthRatio (W n) (W n*L n))))
      atTop (𝓝 (Real.sqrt 0)) at h
    simpa only [Real.sqrt_zero] using h
  have hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) := by
    simpa [poissonObservationErrorScale, R] using hs₂.const_mul (((1+1 : ℝ)^2)*Real.sqrt (1+1))
  have hSep (c c' : Unit) (h : c ≠ c') : Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop :=
    (h (Subsingleton.elim _ _)).elim
  have he (c : Unit) (i : Bool) : Tendsto (fun n ↦ e n c i) atTop (𝓝 (d c i)) := tendsto_const_nhds
  have hGap := tendsto_movingClusteredConditionalNearestGapLaw hCoupling hδ hδ' W L hW hL hN hScale
    a R hR hA hGrowth hSep z hz d e he view () false true hr (by simp [d]) (by simp [d])
  have hCoin := tendsto_movingClusteredNearestCoincidenceProbability hCoupling hδ hδ' W L hW hL hN hScale
    a R hR hA hGrowth hSep z hz d e he view () false true
  let F n := bandNearestPairAtUnfoldedSeparation (W := W n) (L := L n) (s n) (z n) r view
  let C n := {A | (F n A).1 = (F n A).2}
  let E n := bandDistinctNearestPairEvent (W := W n) (L := L n) (s n) (z n) r view
  have hEq n : E n = (C n)ᶜ := rfl
  have hC n : MeasurableSet (C n) := by
    have hF : Measurable (F n) := measurable_bandNearestPairAtUnfoldedSeparation _ _ _ _
    exact measurableSet_eq_fun (measurable_fst.comp hF) (measurable_snd.comp hF)
  have hD n : (matrixLaw (W n) (L n)).real (E n) =
      1 - (matrixLaw (W n) (L n)).real (C n) := by
    rw [hEq n, measureReal_compl (hC n), probReal_univ]
  have hDist : dist (0 : ℂ) (r : ℂ) = r := by
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hCoin' : Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (C n)) atTop
      (𝓝 (PlanarPoissonSample.nearestAtomDistanceProbability r)) := by
    simpa [C, F, bandNearestPairAtUnfoldedSeparation, ringOpenClusteredAnchorRank, a, e, d, s, hDist, PlanarPoissonSample.nearestAtomDistanceProbability] using hCoin
  refine ⟨?_, ?_, ?_⟩
  · change Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (E n)) atTop _
    simpa only [hD, PlanarPoissonSample.nearestAtomDistanceDisagreement] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hCoin'
  · simpa [bandDistinctNearestPairEvent, bandNearestPairAtUnfoldedSeparation,
      ringOpenClusteredAnchorRank, a, e, d, s] using hGap.1
  · let w n (i : Unit × Bool) := (z n + a n i.1 / (s n : ℂ)) + e n i.1 i.2 / (s n : ℂ)
    let G n (A : BandMatrix (W n) (L n)) :=
      (ringOpenClusteredAnchorRank (s n) (w n) (e n) A view () (false, 0),
       ringOpenClusteredAnchorRank (s n) (w n) (e n) A view () (true, 0))
    let V n := {A | (G n A).1 ≠ (G n A).2}
    let hH := PlanarPoissonSample.measurable_nearestPairGapCoordinates r
    have hG n : Measurable (G n) :=
      (measurable_ringOpenClusteredAnchorRank (s n) (w n) (e n) view () (false, 0)).prodMk
        (measurable_ringOpenClusteredAnchorRank (s n) (w n) (e n) view () (true, 0))
    have hF n : Measurable (F n) := measurable_bandNearestPairAtUnfoldedSeparation _ _ _ _
    have h : Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n)) (hH.comp (hG n)) (V n))
        atTop (𝓝 (PlanarPoissonSample.conditionalNearestPairGapProbability r)) := hGap.2.1
    apply h.congr
    intro n
    have hEq : G n = F n := by
      funext A
      simp [G, F, w, e, d, a, ringOpenClusteredAnchorRank, bandNearestPairAtUnfoldedSeparation]
    have hV : V n = E n := by change {A | (G n A).1 ≠ (G n A).2} = _; rw [hEq]; rfl
    have hSame {F₀ F₁ : BandMatrix (W n) (L n) → (ℝ × ℝ) × (ℝ × ℝ)} (h₀ : Measurable F₀)
        (h₁ : Measurable F₁) (h : F₀ = F₁) :
        conditionedObservationLaw (matrixLaw (W n) (L n)) h₀ (E n) =
          conditionedObservationLaw (matrixLaw (W n) (L n)) h₁ (E n) := by cases h; rfl
    change conditionedObservationLaw (matrixLaw (W n) (L n)) (hH.comp (hG n)) (V n) =
      conditionedObservationLaw (matrixLaw (W n) (L n)) (hH.comp (hF n)) (E n)
    rw [hV]
    exact hSame _ _ (congrArg (PlanarPoissonSample.nearestPairGapCoordinates r ∘ ·) hEq)

end NHBandPoisson
