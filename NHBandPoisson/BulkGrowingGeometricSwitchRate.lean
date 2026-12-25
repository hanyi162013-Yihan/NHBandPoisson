module

public import NHBandPoisson.BulkGrowingSwitchCountFamily

/-! A single coupling realizes the strong switch-rate limit in both
matrix views on slowly growing unfolded real segments. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

set_option maxHeartbeats 13000000 in
theorem exists_bandGrowingGeometricSwitchRateCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
        P.map Prod.fst = law.prod openUnitUniform ∧
        (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
        ∀ᵐ p ∂P,
          (∀ᶠ n in atTop, ∀ v : Bool,
            let T := bandSegmentTieTimes (s n) (z n) (r n:ℝ) (cutPairView (p.2 n) v)
            T.Finite ∧ T.ncard = (segmentNearestTieTimes (r n:ℝ) p.1.1).ncard) ∧
          ∀ v : Bool, Tendsto (fun n ↦
            ((bandSegmentTieTimes (s n) (z n) (r n:ℝ) (cutPairView (p.2 n) v)).ncard:ℝ)/(r n:ℝ))
            atTop (𝓝 (4/Real.pi)) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  have hS : Tendsto s atTop atTop := tendsto_bulkMeanUnfoldingScale_atTop W L z hN hDensity
  obtain ⟨r,hR₀,hR,hPhys,hCount⟩ := exists_bandGrowingSwitchCountFamily_on_orderedCoupling
    W L s z hN hS (fun _ ↦ Real.sqrt_nonneg _) P hTarget hAS (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hRReal : Tendsto (fun n ↦ (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  refine ⟨r,hR₀,hR,hPhys,P,hTarget,hSource,?_⟩
  filter_upwards [hCount,hτ.quasiMeasurePreserving.ae ae_tendsto_ncard_segmentNearestTieTimes_div]
    with p hp hPoisson
  have hTogether : ∀ᶠ n in atTop, ∀ v : Bool,
      let T := bandSegmentTieTimes (s n) (z n) (r n:ℝ) (cutPairView (p.2 n) v)
      T.Finite ∧ T.ncard = (segmentNearestTieTimes (r n:ℝ) (τ p)).ncard := by
    simpa only [one_mul] using hp 0
  refine ⟨hTogether,fun v ↦ (hPoisson.comp hRReal).congr' ?_⟩
  filter_upwards [hTogether] with n hn
  exact congrArg (fun k : ℕ ↦ (k:ℝ)/(r n:ℝ)) (hn v).2.symm

end NHBandPoisson
