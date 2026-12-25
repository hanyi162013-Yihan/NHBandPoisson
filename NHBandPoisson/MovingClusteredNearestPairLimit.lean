module

public import NHBandPoisson.MovingClusteredSharedNearestPositionLimit
public import NHBandPoisson.ObservationLawFromCoupling
public import NHBandPoisson.PoissonNearestPairJointLaw

/-! At two moving centers in the same cluster the nearest eigenvalue
pair converges to the complete two-center Poisson law. Conditioning
on distinct selections gives its normalized product-area density. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

set_option maxHeartbeats 16000000 in
theorem tendsto_movingClusteredNearestPairLaw
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{u})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} [Countable C] (a : ℕ → C → ℂ) (R : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {J : Type u} [Countable J] (d : C → J → ℂ) (e : ℕ → C → J → ℂ)
    (he : ∀ c j, Tendsto (fun n ↦ e n c j) atTop (𝓝 (d c j)))
    (view : Bool) (c : C) (j j' : J) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
    let F n (A : BandMatrix (W n) (L n)) :=
      (ringOpenClusteredAnchorRank (s n) (w n) (e n) A view c (j, 0),
       ringOpenClusteredAnchorRank (s n) (w n) (e n) A view c (j', 0))
    let hF n := (measurable_ringOpenClusteredAnchorRank (W := W n) (L := L n) (s n) (w n) (e n) view c (j, 0)).prodMk
      (measurable_ringOpenClusteredAnchorRank (W := W n) (L := L n) (s n) (w n) (e n) view c (j', 0))
    let E n := {A | (F n A).1 ≠ (F n A).2}
    let b := d c j
    let b' := d c j'
    let D := PlanarPoissonSample.distinctNearestPairEvent b b'
    let hG := PlanarPoissonSample.measurable_nearestPairAt b b'
    let Q := observationLaw PlanarPoissonSample.law hG
    let QD := conditionedObservationLaw PlanarPoissonSample.law hG D
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n)) (hF n)) atTop (𝓝 Q) ∧
      (Q : Measure (ℂ × ℂ)) =
        (volume : Measure (ℂ × ℂ)).withDensity (fun u ↦ ENNReal.ofReal (PlanarPoissonSample.distinctNearestPairDensity b b' u)) +
        ((volume : Measure ℂ).withDensity (fun u ↦ ENNReal.ofReal (PlanarPoissonSample.sharedNearestDensity b b' u))).map
          (fun u ↦ (u, u)) ∧
      (b ≠ b' →
        (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (E n)) ∧
        Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n)) (hF n) (E n)) atTop (𝓝 QD) ∧
        (QD : Measure (ℂ × ℂ)) = (PlanarPoissonSample.law D)⁻¹ •
          (volume : Measure (ℂ × ℂ)).withDensity (fun u ↦ ENNReal.ofReal (PlanarPoissonSample.distinctNearestPairDensity b b' u))) := by
  intro s v w F hF E b b' D hG Q QD
  obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale
    C a R hR hA hGrowth hSep z hz J d e he (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
    (fun _ _ ↦ Bornology.isBounded_empty) (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
  let S := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : S) := p.2 n
  let τ (p : S) := p.1.1 c
  let μ n := matrixLaw (W n) (L n)
  let ν := PlanarPoissonSample.law
  let G := PlanarPoissonSample.nearestPairAt b b'
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hSource n⟩
  have hτ : MeasurePreserving τ P ν :=
    (MeasurePreserving.mk (measurable_pi_apply c) (map_independentPlanarPoissonSampleLaw_eval c)).comp
      ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  let U n := π n ⁻¹' E n
  let V := τ ⁻¹' D
  have hJoint : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) ∧
      ∀ᶠ n in atTop, p ∈ U n ↔ p ∈ V := by
    filter_upwards [hAS] with p hp
    have h0 (i : J) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hp view false).2.1 (c, i)) 0
    refine ⟨(h0 j |>.add (he c j)).prodMk_nhds (h0 j' |>.add (he c j')), ?_⟩
    filter_upwards [(hp view false).2.2.2.2 c j j' 0 0] with n h
    exact not_congr h
  refine ⟨tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ hF hG (hJoint.mono fun _ p ↦ p.1),
    PlanarPoissonSample.map_law_nearestPairAt_eq b b', ?_⟩
  intro hDistinct
  have hPos : 0 < ν.real D := PlanarPoissonSample.real_distinctNearestPairEvent_pos hDistinct
  have hD : MeasurableSet D := PlanarPoissonSample.measurableSet_distinctNearestPairEvent b b'
  have hEq n : MeasurableSet {A | (F n A).1 = (F n A).2} :=
    measurableSet_eq_fun (measurable_fst.comp (hF n)) (measurable_snd.comp (hF n))
  have hE n : MeasurableSet (E n) := (hEq n).compl
  have hProb := tendsto_movingClusteredNearestCoincidenceProbability hCoupling hδ hδ' W L hW hL hN
    hScale a R hR hA hGrowth hSep z hz d e he view c j j'
  have hLt : PlanarPoissonSample.law.real
      {p | PlanarPoissonSample.nearestAtomAt b p = PlanarPoissonSample.nearestAtomAt b' p} < 1 := by
    rw [PlanarPoissonSample.nearestAtomAt_eq_probability_eq_of_distance]
    exact PlanarPoissonSample.nearestAtomDistanceProbability_lt_one (dist_ne_zero.mpr hDistinct)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hProb.eventually (Iio_mem_nhds hLt)] with n hn
    change 0 < (μ n).real {A | (F n A).1 = (F n A).2}ᶜ
    rw [measureReal_compl (hEq n), probReal_univ]
    exact sub_pos.mpr hn
  · have hVPos : 0 < P.real V := by
      change 0 < P.real (τ ⁻¹' D)
      rw [← map_measureReal_apply hτ.measurable hD, hτ.map_eq]
      exact hPos
    have h := tendsto_conditionedObservationLaw_of_ae_eventually_mem_iff P
      (fun n ↦ (hF n).comp (hπ n).measurable) (hG.comp hτ.measurable)
      (fun n ↦ (hπ n).measurable (hE n)) (hτ.measurable hD) hVPos hJoint
    have hSourceLaw n := conditionedObservationLaw_comp_of_measurePreserving (hπ n) (hF n) (hE n)
    have hTargetLaw := conditionedObservationLaw_comp_of_measurePreserving hτ hG hD
    simpa only [U, V, hSourceLaw, hTargetLaw] using h
  · have hD₀ : ν D ≠ 0 := fun h ↦ hPos.ne' (by simp [measureReal_def, h])
    rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hD₀]
    exact PlanarPoissonSample.map_cond_law_distinctNearestPair_eq_withDensity b b'

end NHBandPoisson
