module

public import NHBandPoisson.BulkGrowingSwitchCountFamily
public import NHBandPoisson.MonotoneUnitIntervalProfile
public import Mathlib.Data.Nat.Pairing

/-! On a growing unfolded segment, the cumulative switch count
per unit length tends uniformly to the linear intensity profile. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

def positiveGridFraction (k : ℕ) : ℝ :=
  min 1 ((((Nat.unpair k).1+1:ℕ):ℝ)/(((Nat.unpair k).2+1:ℕ):ℝ))

theorem positiveGridFraction_pos (k : ℕ) : 0 < positiveGridFraction k := by
  unfold positiveGridFraction
  positivity

theorem exists_positiveGridFraction_eq {j m : ℕ} (hj : 0 < j) (hjm : j ≤ m) :
    ∃ k, positiveGridFraction k = (j:ℝ)/m := by
  have hm : 0 < m := hj.trans_le hjm
  refine ⟨Nat.pair (j-1) (m-1),?_⟩
  unfold positiveGridFraction
  rw [Nat.unpair_pair]
  simp only [Prod.fst,Nat.sub_add_cancel hj,Nat.sub_add_cancel hm]
  exact min_eq_right ((div_le_one (by exact_mod_cast hm : (0:ℝ) < (m:ℝ))).mpr (by exact_mod_cast hjm))

def bandGeometricSwitchProfile {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (A : BandMatrix W L)
    (t : ℝ) : ℝ :=
  ((bandSegmentTieTimes s z (t*r) A).ncard:ℝ)/r

set_option maxHeartbeats 21000000 in
theorem exists_bandGrowingSwitchProfileCoupling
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
            (bandSegmentTieTimes (s n) (z n) (r n:ℝ) (cutPairView (p.2 n) v)).Finite) ∧
          ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ v : Bool, ∀ t ∈ Icc (0:ℝ) 1,
            |bandGeometricSwitchProfile (s n) (z n) (r n:ℝ) (cutPairView (p.2 n) v) t-(4/Real.pi)*t| < ε := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  have hS : Tendsto s atTop atTop := tendsto_bulkMeanUnfoldingScale_atTop W L z hN hDensity
  obtain ⟨r,hR₀,hR,hPhys,hCount⟩ := exists_bandGrowingSwitchCountFamily_on_orderedCoupling
    W L s z hN hS (fun _ ↦ Real.sqrt_nonneg _) P hTarget hAS positiveGridFraction positiveGridFraction_pos
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨r,hR₀,hR,hPhys,P,hTarget,hSource,?_⟩
  filter_upwards [hCount,hτ.quasiMeasurePreserving.ae ae_tendsto_ncard_segmentNearestTieTimes_div]
    with p hp hPoisson
  let G (v : Bool) (n : ℕ) (t : ℝ) :=
    bandGeometricSwitchProfile (s n) (z n) (r n:ℝ) (cutPairView (p.2 n) v) t
  have hRP (n : ℕ) : 0 < (r n:ℝ) := by exact_mod_cast hR₀ n
  have hRR : Tendsto (fun n ↦ (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hFull : ∀ᶠ n in atTop, ∀ v : Bool,
      (bandSegmentTieTimes (s n) (z n) (r n:ℝ) (cutPairView (p.2 n) v)).Finite := by
    obtain ⟨j,hj⟩ := exists_positiveGridFraction_eq Nat.zero_lt_one (le_refl (1:ℕ))
    have he : positiveGridFraction j = 1 := by simpa only [Nat.cast_one,div_one] using hj
    filter_upwards [hp j] with n hn
    intro v
    simpa only [he,one_mul] using (hn v).1
  have hGrid (v : Bool) (j : ℕ) : Tendsto (fun n ↦ G v n (positiveGridFraction j)) atTop
      (𝓝 ((4/Real.pi)*positiveGridFraction j)) := by
    let u := positiveGridFraction j
    have hu : 0 < u := positiveGridFraction_pos j
    have hScaled : Tendsto (fun n ↦ u*(r n:ℝ)) atTop atTop := hRR.const_mul_atTop hu
    have hRate := (hPoisson.comp hScaled).const_mul u
    rw [mul_comm u (4/Real.pi)] at hRate
    apply hRate.congr'
    filter_upwards [hp j] with n hn
    change u*(((segmentNearestTieTimes (u*(r n:ℝ)) (τ p)).ncard:ℝ)/(u*(r n:ℝ))) =
      ((bandSegmentTieTimes (s n) (z n) (u*(r n:ℝ)) (cutPairView (p.2 n) v)).ncard:ℝ)/(r n:ℝ)
    have he : (bandSegmentTieTimes (s n) (z n) (u*(r n:ℝ)) (cutPairView (p.2 n) v)).ncard =
        (segmentNearestTieTimes (u*(r n:ℝ)) (τ p)).ncard := (hn v).2
    rw [he]
    let A : ℝ := (segmentNearestTieTimes (u*(r n:ℝ)) (τ p)).ncard
    change u*(A/(u*(r n:ℝ))) = A/(r n:ℝ)
    field_simp [hu.ne',(hRP n).ne']
  have hMono (v : Bool) : ∀ᶠ n in atTop, MonotoneOn (G v n) (Icc 0 1) := by
    filter_upwards [hFull] with n hn
    intro t ht u hu htu
    let X := bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)
    have hFin : (nearestTieTimes X ∩ Ioo 0 (u*(r n:ℝ))).Finite :=
      (hn v).subset (inter_subset_inter_right _ (Ioo_subset_Ioo_right (by nlinarith [hu.2,(hRP n).le])))
    apply div_le_div_of_nonneg_right _ (hRP n).le
    apply Nat.cast_le.mpr
    exact ncard_le_ncard (inter_subset_inter_right _
      (Ioo_subset_Ioo_right (mul_le_mul_of_nonneg_right htu (hRP n).le))) hFin
  refine ⟨hFull,fun ε hε ↦ eventually_all.mpr fun v ↦ ?_⟩
  apply eventually_uniform_unitInterval_of_monotone_grids (by positivity : 0 ≤ 4/Real.pi) (hMono v) ?_ ε hε
  intro m hm j hj
  by_cases hJ : 0 < j
  · obtain ⟨k,hk⟩ := exists_positiveGridFraction_eq hJ hj
    rw [← hk]
    exact hGrid v k
  · have hj₀ : j = 0 := by omega
    subst j
    simp [G,bandGeometricSwitchProfile,bandSegmentTieTimes]

end NHBandPoisson
