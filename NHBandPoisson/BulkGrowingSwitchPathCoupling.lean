module

public import NHBandPoisson.BandInterpolatedSwitchPath
public import NHBandPoisson.BulkGrowingSwitchCountFamily

/-! The ordered spectral coupling simultaneously matches every
integer time on a growing unfolded mesh in both matrix views. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

set_option maxHeartbeats 10000000 in
theorem exists_bandGrowingSwitchGridCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
        P.map Prod.fst = law.prod openUnitUniform ∧
        (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
        ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ v : Bool,
          (bandSegmentTieTimes (s n) (z n) (r n:ℝ) (cutPairView (p.2 n) v)).Finite ∧
          ∀ j ≤ r n, bandSegmentSwitchCountAtNat (s n) (z n) j (p.2 n) v =
            poissonLineSwitchCountReal (j:ℝ) p.1.1 := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  have hS : Tendsto s atTop atTop := tendsto_bulkMeanUnfoldingScale_atTop W L z hN hDensity
  obtain ⟨r,hR₀,hR,hShrink,hGrid⟩ := exists_bandGrowingSwitchCountGrid_on_orderedCoupling
    W L s z hN hS (fun _ ↦ Real.sqrt_nonneg _) P hTarget hAS
    (fun _ j ↦ ((j+1:ℕ):ℝ)) (fun _ _ ↦ by positivity)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hRead : ∀ᵐ p ∂law, ∀ j : ℕ, poissonLineSwitchCountReal (j:ℝ) p =
      ((segmentNearestTieTimes (j:ℝ) p).ncard:ℝ) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [ae_poissonLineSwitchObservation_measure_eq_count_ncard measurableSet_Ioo
      (isBounded_Ioo 0 (j:ℝ))] with p hp
    change ((poissonLineSwitchObservation p).measure (Ioo 0 (j:ℝ))).toReal =
      ((nearestTieTimes (radialSpectralPoint p) ∩ Ioo 0 (j:ℝ)).ncard:ℝ)
    rw [hp,ENNReal.toReal_natCast]
  refine ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,?_⟩
  filter_upwards [hGrid,hτ.quasiMeasurePreserving.ae hRead] with p hp hC
  filter_upwards [hp] with n hn
  intro v
  refine ⟨?_,?_⟩
  · let k : Fin (r n) := ⟨r n-1,by have := hR₀ n; omega⟩
    have hk : k.val+1 = r n := Nat.sub_add_cancel (hR₀ n)
    have hFin := (hn k v).1
    change (bandSegmentTieTimes (s n) (z n) ((k.val+1:ℕ):ℝ) (cutPairView (p.2 n) v)).Finite at hFin
    rwa [hk] at hFin
  · intro j hj
    rcases j.eq_zero_or_pos with h | h
    · subst j
      simp [poissonLineSwitchCountReal,poissonLineSwitchCount]
    · let k : Fin (r n) := ⟨j-1,by omega⟩
      have hk : k.val+1 = j := Nat.sub_add_cancel h
      have hEq := (hn k v).2
      change (bandSegmentTieTimes (s n) (z n) ((k.val+1:ℕ):ℝ) (cutPairView (p.2 n) v)).ncard =
        (segmentNearestTieTimes ((k.val+1:ℕ):ℝ) (τ p)).ncard at hEq
      rw [hk] at hEq
      rw [hC j,bandSegmentSwitchCountAtNat,hEq]

set_option maxHeartbeats 10000000 in
theorem exists_bandGrowingSwitchPathCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
        P.map Prod.fst = law.prod openUnitUniform ∧
        (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
        ∀ᵐ p ∂P, ∀ᶠ n in atTop,
          bandJointInterpolatedCenteredSwitchPath (s n) (z n) (r n) (p.2 n) =
            fun _ ↦ poissonInterpolatedCenteredSwitchPath (r n) p.1.1 := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hGrid⟩ :=
    exists_bandGrowingSwitchGridCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,?_⟩
  filter_upwards [hGrid,hτ.quasiMeasurePreserving.ae ae_poissonLineSwitchCountReal_sub_eq_unitCount] with p hp hUnit
  filter_upwards [hp] with n hn
  funext v
  exact bandJointInterpolatedCenteredSwitchPath_eq_of_counts (s n) (z n) (r n) (p.2 n) v (τ p) (hn v).2 hUnit

end NHBandPoisson
