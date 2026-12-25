module

public import NHBandPoisson.BulkAffineGeometricSwitchTimes
public import NHBandPoisson.SwitchMeasureFiniteEnumeration
public import NHBandPoisson.FiniteObservationPushforward
public import NHBandPoisson.WeakObservationLawStability

/-! Weak convergence of the actual switch measures holds jointly on
countably many prescribed affine segments in both matrix views. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

def poissonAffineSegmentSwitchObservation (a u : ℂ) (r : ℝ) (p : State) : FiniteBorelObservation ℝ :=
  ⟨⟨(affineSwitchObservation a u p).measure.restrict (Ioo 0 r),⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top)⟩⟩⟩

theorem measurable_poissonAffineSegmentSwitchObservation (a u : ℂ) (r : ℝ) :
    Measurable (poissonAffineSegmentSwitchObservation a u r) := by
  apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
  apply Measure.measurable_of_measurable_coe
  intro B hB
  change Measurable (fun p ↦ ((affineSwitchObservation a u p).measure.restrict (Ioo 0 r)) B)
  simp_rw [Measure.restrict_apply hB]
  exact (LocallyFiniteBorelObservation.measurable_borelMass (hB.inter measurableSet_Ioo)).comp
    (measurable_affineSwitchObservation a u)

def bandAffineSegmentSwitchObservation {W L : ℕ} (s : ℝ) (z a u : ℂ) (r : ℝ)
    (A : BandMatrix W L) : FiniteBorelObservation ℝ :=
  segmentSwitchObservation (fun i ↦ u⁻¹*(bandSegmentUnfoldedPoints s z A i-a)) r

theorem measurable_bandAffineSegmentSwitchObservation {W L : ℕ} (s : ℝ) (z a u : ℂ) (r : ℝ) :
    Measurable (bandAffineSegmentSwitchObservation (W := W) (L := L) s z a u r) :=
  measurable_segmentSwitchObservation
    (fun i ↦ (((measurable_pi_apply i).comp (measurable_unfoldedRingEigenvalues s z)).sub_const a).const_mul u⁻¹) r

def bandJointAffineSwitchObservation {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) (r : I → ℝ) (A : BandMatrix W L) (i : I) (v : Bool) : FiniteBorelObservation ℝ :=
  bandAffineSegmentSwitchObservation s z (a i) (u i) (r i) (cutPairView A v)

theorem measurable_bandJointAffineSwitchObservation {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) (r : I → ℝ) :
    Measurable (bandJointAffineSwitchObservation (W := W) (L := L) s z a u r) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun v ↦
    (measurable_bandAffineSegmentSwitchObservation s z (a i) (u i) (r i)).comp (measurable_cutPairView W L v)

def poissonDiagonalAffineSwitchObservation {I : Type*} (a u : I → ℂ) (r : I → ℝ)
    (p : State) (i : I) (_ : Bool) : FiniteBorelObservation ℝ :=
  poissonAffineSegmentSwitchObservation (a i) (u i) (r i) p

theorem measurable_poissonDiagonalAffineSwitchObservation {I : Type*} (a u : I → ℂ) (r : I → ℝ) :
    Measurable (poissonDiagonalAffineSwitchObservation a u r) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_poissonAffineSegmentSwitchObservation (a i) (u i) (r i)

set_option maxHeartbeats 19000000 in
theorem exists_bandMovingAffineSwitchPushforwardCoupling
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T1Space Y]
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (aₙ uₙ : ℕ → I → ℂ) (rₙ : ℕ → I → ℝ)
    (huₙ : ∀ n i, ‖uₙ n i‖ = 1) (hrₙ : ∀ n i, 0 < rₙ n i)
    (a u : I → ℂ) (r : I → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hU : ∀ i, Tendsto (fun n ↦ uₙ n i) atTop (𝓝 (u i)))
    (hR : ∀ i, Tendsto (fun n ↦ rₙ n i) atTop (𝓝 (r i)))
    (gₙ : ℕ → I → ℝ → Y) (g : I → ℝ → Y)
    (hgₙ : ∀ n i, Measurable (gₙ n i)) (hg : ∀ i, Measurable (g i))
    (hG : ∀ i {f : ℕ → ℝ} {t : ℝ}, Tendsto f atTop (𝓝 t) →
      Tendsto (fun n ↦ gₙ n i (f n)) atTop (𝓝 (g i t))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P,
        Tendsto (fun n i v ↦ FiniteBorelObservation.pushforward (gₙ n i)
          (bandJointAffineSwitchObservation (s n) (z n) (aₙ n) (uₙ n) (rₙ n) (p.2 n) i v)) atTop
          (𝓝 (fun i v ↦ FiniteBorelObservation.pushforward (g i)
            (poissonDiagonalAffineSwitchObservation a u r p.1.1 i v))) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hEach (i : I) : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ FiniteBorelObservation.pushforward (gₙ n i)
        (bandJointAffineSwitchObservation (s n) (z n) (aₙ n) (uₙ n) (rₙ n) (p.2 n) i v)) atTop
        (𝓝 (FiniteBorelObservation.pushforward (g i)
          (poissonAffineSegmentSwitchObservation (a i) (u i) (r i) (τ p)))) := by
    filter_upwards [ae_bandMovingAffineGeometricSwitchTime_on_orderedCoupling W L s z hN P hTarget hAS
      (fun n ↦ aₙ n i) (fun n ↦ uₙ n i) (fun n ↦ rₙ n i) (fun n ↦ huₙ n i) (fun n ↦ hrₙ n i)
      (a i) (u i) (hu i) (hr i) (hA i) (hU i) (hR i),
      hτ.quasiMeasurePreserving.ae (ae_affineSwitchObservation_measure_eq_count (a i) (u i) (hu i))]
      with p ⟨E,hE,T,F,hT,hInj,hNear,hTie⟩ hPoisson
    let : Fintype E := hE.fintype
    have hLimit : poissonAffineSegmentSwitchObservation (a i) (u i) (r i) (τ p) =
        FiniteBorelObservation.ofAtoms Finset.univ T := by
      apply FiniteBorelObservation.isEmbedding_finiteMeasure.injective
      apply FiniteMeasure.toMeasure_injective
      change (affineSwitchObservation (a i) (u i) (τ p)).measure.restrict (Ioo 0 (r i)) =
        ∑ j, Measure.dirac (T j)
      rw [hPoisson,Measure.restrict_restrict measurableSet_Ioo,inter_comm,hT,count_restrict_range_eq_sum_dirac hInj]
    intro v
    rw [hLimit,FiniteBorelObservation.pushforward_ofAtoms (hg i)]
    have hNearImage : Tendsto (fun n ↦ gₙ n i ∘ F n v) atTop (𝓝 (g i ∘ T)) :=
      tendsto_pi_nhds.mpr fun j ↦ hG i (tendsto_pi_nhds.mp (hNear v) j)
    have hConv := (FiniteBorelObservation.continuous_ofAtoms (X := Y)
      (Finset.univ : Finset E)).continuousAt.tendsto.comp hNearImage
    refine hConv.congr' ?_
    filter_upwards [hTie] with n hn
    let A := cutPairView (p.2 n) v
    let x := bandSegmentUnfoldedPoints (s n) (z n) A
    let y (j : Fin (Fintype.card (Site (W n) (L n)))) := (uₙ n i)⁻¹*(x j-aₙ n i)
    have hRange : nearestTieTimes y ∩ Ioo 0 (rₙ n i) = range (F n v) := by
      have hV := (hn v).2
      change affineNearestTieTimes x (aₙ n i) (uₙ n i) ∩ Ioo 0 (rₙ n i) = range (F n v) at hV
      rwa [affineNearestTieTimes_eq_normalized x _ _ (huₙ n i)] at hV
    have hFinite : (nearestTieTimes y ∩ Ioo 0 (rₙ n i)).Finite := hRange.symm ▸ finite_range _
    have hCurrent : bandJointAffineSwitchObservation (s n) (z n) (aₙ n) (uₙ n) (rₙ n) (p.2 n) i v =
        FiniteBorelObservation.ofAtoms Finset.univ (F n v) :=
      segmentSwitchObservation_eq_ofAtoms y (rₙ n i) (hn v).1
        ((image_segmentProperTiePairs_eq_of_finite y _ hFinite).trans hRange)
    rw [hCurrent,FiniteBorelObservation.pushforward_ofAtoms (hgₙ n i)]
    rfl
  refine ⟨P,hTarget,hSource,?_⟩
  filter_upwards [ae_all_iff.mpr hEach] with p hp
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (hp i)

theorem exists_bandMovingAffineSwitchMeasureFamilyCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (aₙ uₙ : ℕ → I → ℂ) (rₙ : ℕ → I → ℝ)
    (huₙ : ∀ n i, ‖uₙ n i‖ = 1) (hrₙ : ∀ n i, 0 < rₙ n i)
    (a u : I → ℂ) (r : I → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hU : ∀ i, Tendsto (fun n ↦ uₙ n i) atTop (𝓝 (u i)))
    (hR : ∀ i, Tendsto (fun n ↦ rₙ n i) atTop (𝓝 (r i))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P,
        Tendsto (fun n ↦ bandJointAffineSwitchObservation (s n) (z n) (aₙ n) (uₙ n) (rₙ n) (p.2 n)) atTop
          (𝓝 (poissonDiagonalAffineSwitchObservation a u r p.1.1)) := by
  simpa only [FiniteBorelObservation.pushforward_id] using
    exists_bandMovingAffineSwitchPushforwardCoupling hOrder hδ hδ' W L hW hL hN hScale z hz
      aₙ uₙ rₙ huₙ hrₙ a u r hu hr hA hU hR (fun _ _ ↦ id) (fun _ ↦ id)
      (fun _ _ ↦ measurable_id) (fun _ ↦ measurable_id) (by intro i f t h; exact h)

theorem exists_bandAffineSwitchMeasureFamilyCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (a u : I → ℂ) (r : I → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P,
        Tendsto (fun n ↦ bandJointAffineSwitchObservation (s n) (z n) a u r (p.2 n)) atTop
          (𝓝 (poissonDiagonalAffineSwitchObservation a u r p.1.1)) :=
  exists_bandMovingAffineSwitchMeasureFamilyCoupling hOrder hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ r) (fun _ ↦ hu) (fun _ ↦ hr) a u r hu hr
    (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)

def bandJointAffineSwitchLaw {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) (r : I → ℝ) : ProbabilityMeasure (I → Bool → FiniteBorelObservation ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointAffineSwitchObservation s z a u r)

def poissonDiagonalAffineSwitchLaw {I : Type*} (a u : I → ℂ) (r : I → ℝ) :
    ProbabilityMeasure (I → Bool → FiniteBorelObservation ℝ) :=
  observationLaw law (measurable_poissonDiagonalAffineSwitchObservation a u r)

set_option maxHeartbeats 16000000 in
theorem tendsto_bandJointMovingAffineSwitchLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (aₙ uₙ : ℕ → I → ℂ) (rₙ : ℕ → I → ℝ)
    (huₙ : ∀ n i, ‖uₙ n i‖ = 1) (hrₙ : ∀ n i, 0 < rₙ n i)
    (a u : I → ℂ) (r : I → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hU : ∀ i, Tendsto (fun n ↦ uₙ n i) atTop (𝓝 (u i)))
    (hR : ∀ i, Tendsto (fun n ↦ rₙ n i) atTop (𝓝 (r i))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ bandJointAffineSwitchLaw (W := W n) (L := L n) (s n) (z n) (aₙ n) (uₙ n) (rₙ n))
      atTop (𝓝 (poissonDiagonalAffineSwitchLaw a u r)) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ :=
    exists_bandMovingAffineSwitchMeasureFamilyCoupling hOrder hδ hδ' W L hW hL hN hScale z hz
      aₙ uₙ rₙ huₙ hrₙ a u r hu hr hA hU hR
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : Ω) := p.2 n
  let τ (p : Ω) := p.1.1
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hτLaw : P.map τ = law := by
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hτLaw.symm ▸ inferInstance)
  let X n := bandJointAffineSwitchObservation (W := W n) (L := L n) (s n) (z n) (aₙ n) (uₙ n) (rₙ n)
  let Z := poissonDiagonalAffineSwitchObservation a u r
  have hX n : Measurable (X n) := measurable_bandJointAffineSwitchObservation _ _ _ _ _
  have hZ : Measurable Z := measurable_poissonDiagonalAffineSwitchObservation a u r
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hX n).comp (hπ n)) (hZ.comp hτ) hAS
  have hTo : observationLaw P (hZ.comp hτ) = poissonDiagonalAffineSwitchLaw a u r := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (Z ∘ τ) = law.map Z
    rw [← Measure.map_map hZ hτ,hτLaw]
  rw [hTo] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (X n ∘ π n) = (matrixLaw (W n) (L n)).map (X n)
  rw [← Measure.map_map (hX n) (hπ n),hSource]

theorem tendsto_bandJointAffineSwitchLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (a u : I → ℂ) (r : I → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ bandJointAffineSwitchLaw (W := W n) (L := L n) (s n) (z n) a u r)
      atTop (𝓝 (poissonDiagonalAffineSwitchLaw a u r)) :=
  tendsto_bandJointMovingAffineSwitchLaw hOrder hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ r) (fun _ ↦ hu) (fun _ ↦ hr) a u r hu hr
    (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)

end NHBandPoisson
