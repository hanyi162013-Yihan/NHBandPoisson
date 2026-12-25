module

public import NHBandPoisson.BulkAffineSwitchPointProcess
public import NHBandPoisson.BoundaryMembershipStability

/-! Every window with null boundary has an eventually exact switch
count, on each of countably many coupled affine segments. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

theorem ae_disjoint_affineNearestTieTimes_of_volume_null (a u : ℂ) (hu : ‖u‖ = 1)
    (r : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (hNull : volume (B ∩ Ioo 0 r) = 0) :
    ∀ᵐ p ∂law, Disjoint (affineNearestTieTimes (radialSpectralPoint p) a u ∩ Ioo 0 r) B := by
  let V := B ∩ Ioo 0 r
  have hV : MeasurableSet V := hB.inter measurableSet_Ioo
  have hM : Measurable (fun p ↦ (affineSwitchObservation a u p).measure V) :=
    (Measure.measurable_coe hV).comp
      (LocallyFiniteBorelObservation.measurable_measure.comp (measurable_affineSwitchObservation a u))
  have hZero : (∫⁻ p, (affineSwitchObservation a u p).measure V ∂law) = 0 := by
    rw [lintegral_affineSwitchObservation_eq hV a u hu]
    exact mul_eq_zero.mpr (Or.inr hNull)
  filter_upwards [(lintegral_eq_zero_iff hM).mp hZero,ae_affineSwitchObservation_measure_eq_count a u hu]
    with p hp hP
  change (affineSwitchObservation a u p).measure V = 0 at hp
  rw [hP,Measure.restrict_apply hV,Measure.count_eq_zero_iff] at hp
  apply disjoint_left.mpr
  intro t ht hBt
  have he : t ∈ V ∩ affineNearestTieTimes (radialSpectralPoint p) a u :=
    ⟨⟨hBt,ht.2⟩,ht.1⟩
  rw [hp] at he
  exact he

private theorem ncard_range_inter_of_injective {I : Type*} {f : I → ℝ} (hf : Injective f)
    (B : Set ℝ) : (range f ∩ B).ncard = (f ⁻¹' B).ncard := by
  rw [← ncard_image_of_injective _ hf,image_preimage_eq_inter_range,inter_comm]

set_option maxHeartbeats 18000000 in
theorem exists_bandMovingAffineSwitchWindowFamilyCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I J : Type*} [Countable I] [Countable J]
    (aₙ uₙ : ℕ → I → ℂ) (rₙ : ℕ → I → ℝ)
    (huₙ : ∀ n i, ‖uₙ n i‖ = 1) (hrₙ : ∀ n i, 0 < rₙ n i)
    (a u : I → ℂ) (r : I → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hU : ∀ i, Tendsto (fun n ↦ uₙ n i) atTop (𝓝 (u i)))
    (hR : ∀ i, Tendsto (fun n ↦ rₙ n i) atTop (𝓝 (r i)))
    (Bₙ : ℕ → I → J → Set ℝ) (B : I → J → Set ℝ)
    (hB : ∀ i j, volume (frontier (B i j) ∩ Ioo 0 (r i)) = 0)
    (hMove : ∀ i j {t : ℝ}, t ∉ frontier (B i j) → ∀ {f : ℕ → ℝ},
      Tendsto f atTop (𝓝 t) → ∀ᶠ n in atTop, f n ∈ Bₙ n i j ↔ t ∈ B i j) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, ∀ i j, ∀ᶠ n in atTop, ∀ v : Bool,
        (bandAffineSegmentTieTimes (s n) (z n) (aₙ n i) (uₙ n i) (rₙ n i) (cutPairView (p.2 n) v) ∩ Bₙ n i j).ncard =
          ((affineNearestTieTimes (radialSpectralPoint p.1.1) (a i) (u i) ∩ Ioo 0 (r i)) ∩ B i j).ncard := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hG := ae_all_iff.mpr (fun i : I ↦ ae_bandMovingAffineGeometricSwitchTime_on_orderedCoupling W L s z hN P
    hTarget hAS (fun n ↦ aₙ n i) (fun n ↦ uₙ n i) (fun n ↦ rₙ n i)
    (fun n ↦ huₙ n i) (fun n ↦ hrₙ n i) (a i) (u i) (hu i) (hr i) (hA i) (hU i) (hR i))
  have hNull : ∀ᵐ p ∂P, ∀ i j, Disjoint
      (affineNearestTieTimes (radialSpectralPoint (τ p)) (a i) (u i) ∩ Ioo 0 (r i)) (frontier (B i j)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hτ.quasiMeasurePreserving.ae
      (ae_disjoint_affineNearestTieTimes_of_volume_null (a i) (u i) (hu i) (r i)
        isClosed_frontier.measurableSet (hB i j))
  refine ⟨P,hTarget,hSource,?_⟩
  filter_upwards [hG,hNull] with p hp hNull
  intro i j
  obtain ⟨E,hE,T,F,hT,hInj,hNear,hTie⟩ := hp i
  let : Fintype E := hE.fintype
  apply eventually_all.mpr
  intro v
  have hAvoid (k : E) : T k ∉ frontier (B i j) :=
    fun he ↦ disjoint_left.mp (hNull i j) (hT.symm ▸ mem_range_self k) he
  have hMem : ∀ᶠ n in atTop, ∀ k : E, F n v k ∈ Bₙ n i j ↔ T k ∈ B i j :=
    eventually_all.mpr fun k ↦ hMove i j (hAvoid k) (tendsto_pi_nhds.mp (hNear v) k)
  filter_upwards [hTie,hMem] with n hn hM
  have he : F n v ⁻¹' Bₙ n i j = T ⁻¹' B i j := Set.ext hM
  rw [(hn v).2,hT,ncard_range_inter_of_injective (hn v).1,ncard_range_inter_of_injective hInj,he]

theorem exists_bandAffineSwitchWindowFamilyCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I J : Type*} [Countable I] [Countable J]
    (a u : I → ℂ) (r : I → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i)
    (B : I → J → Set ℝ) (hB : ∀ i j, volume (frontier (B i j) ∩ Ioo 0 (r i)) = 0) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, ∀ i j, ∀ᶠ n in atTop, ∀ v : Bool,
        (bandAffineSegmentTieTimes (s n) (z n) (a i) (u i) (r i) (cutPairView (p.2 n) v) ∩ B i j).ncard =
          ((affineNearestTieTimes (radialSpectralPoint p.1.1) (a i) (u i) ∩ Ioo 0 (r i)) ∩ B i j).ncard :=
  exists_bandMovingAffineSwitchWindowFamilyCoupling hOrder hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ r) (fun _ ↦ hu) (fun _ ↦ hr) a u r hu hr
    (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ B) B hB (by
      intro i j t ht f hf
      exact eventually_mem_iff_of_tendsto_of_notMem_frontier hf ht)

end NHBandPoisson
