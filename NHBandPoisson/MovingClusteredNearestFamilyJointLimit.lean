module

public import NHBandPoisson.MovingClusteredSharedNearestPositionLimit
public import NHBandPoisson.ObservationLawFromCoupling
public import NHBandPoisson.PoissonNearestFamilyJointLaw

/-! The finite array of nearest eigenvalues at moving centers has
the full Poisson partition law, including weak limits conditional on
the equality partition of the finite matrix selections. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

theorem measurableSet_setoidKer_eq {Ω K : Type*} [MeasurableSpace Ω] [Countable K]
    {F : Ω → K → ℂ} (hF : Measurable F) (s : Setoid K) :
    MeasurableSet {x | Setoid.ker (F x) = s} := by
  have hEq : {x | Setoid.ker (F x) = s} = ⋂ i, ⋂ j, {x | F x i = F x j ↔ s i j} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact Setoid.ext_iff
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have h := measurableSet_eq_fun ((measurable_pi_apply i).comp hF) ((measurable_pi_apply j).comp hF)
  by_cases hs : s i j
  · simpa [hs] using h
  · simp only [hs, iff_false]
    exact h.compl

set_option maxHeartbeats 20500000 in
theorem tendsto_movingClusteredNearestFamilyJointLaw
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
    (view : Bool) (c : C) {K : Type*} [Finite K] (j : K → J) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
    let F n (A : BandMatrix (W n) (L n)) (i : K) :=
      ringOpenClusteredAnchorRank (s n) (w n) (e n) A view c (j i, 0)
    let hF n : Measurable (F n) := measurable_pi_iff.mpr fun i ↦
      measurable_ringOpenClusteredAnchorRank (s n) (w n) (e n) view c (j i, 0)
    let b (i : K) := d c (j i)
    let G (p : PlanarPoissonSample.State) (i : K) := PlanarPoissonSample.nearestAtomAt (b i) p
    let hG : Measurable G := measurable_pi_iff.mpr fun i ↦ PlanarPoissonSample.measurable_nearestAtomAt (b i)
    let μ n := matrixLaw (W n) (L n)
    let ν := PlanarPoissonSample.law
    let Q := observationLaw ν hG
    let E n (S : Setoid K) := {A | Setoid.ker (F n A) = S}
    let D (S : Setoid K) := {p | PlanarPoissonSample.nearestFamilyEquality b p = S}
    Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 Q) ∧
      (Q : Measure (K → ℂ)) = Measure.sum (PlanarPoissonSample.nearestFamilyStratumMeasure b) ∧
      ∀ S : Setoid K,
        Tendsto (fun n ↦ (μ n).real (E n S)) atTop (𝓝 (ν.real (D S))) ∧
        ((PlanarPoissonSample.nearestPartitionEligible b (Quotient.mk S)).Nonempty →
          (∀ᶠ n in atTop, 0 < (μ n).real (E n S)) ∧
          Tendsto (fun n ↦ conditionedObservationLaw (μ n) (hF n) (E n S)) atTop
            (𝓝 (conditionedObservationLaw ν hG (D S))) ∧
          (conditionedObservationLaw ν hG (D S) : Measure (K → ℂ)) =
            (ν (D S))⁻¹ • PlanarPoissonSample.nearestFamilyStratumMeasure b S) := by
  intro s v w F hF b G hG μ ν Q E D
  obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale
    C a R hR hA hGrowth hSep z hz J d e he (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
    (fun _ _ ↦ Bornology.isBounded_empty) (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
  let Ω := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : Ω) := p.2 n
  let τ (p : Ω) := p.1.1 c
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hSource n⟩
  have hτ : MeasurePreserving τ P ν :=
    (MeasurePreserving.mk (measurable_pi_apply c) (map_independentPlanarPoissonSampleLaw_eval c)).comp
      ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  have hJoint : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) ∧
      ∀ᶠ n in atTop, Setoid.ker (F n (π n p)) = Setoid.ker (G (τ p)) := by
    filter_upwards [hAS] with p hp
    have hRank (i : K) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hp view false).2.1 (c, j i)) 0
    refine ⟨tendsto_pi_nhds.mpr fun i ↦ (hRank i).add (he c (j i)), ?_⟩
    have hPairs (i k : K) : ∀ᶠ n in atTop, F n (π n p) i = F n (π n p) k ↔ G (τ p) i = G (τ p) k :=
      (hp view false).2.2.2.2 c (j i) (j k) 0 0
    filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (hPairs i))] with n h
    exact Setoid.ext h
  refine ⟨tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ hF hG (hJoint.mono fun _ p ↦ p.1),
    PlanarPoissonSample.map_law_nearestFamily_eq_measureSum b, ?_⟩
  intro S
  have hE n : MeasurableSet (E n S) := measurableSet_setoidKer_eq (hF n) S
  have hD : MeasurableSet (D S) := measurableSet_setoidKer_eq hG S
  let U n := π n ⁻¹' E n S
  let V := τ ⁻¹' D S
  have hU n : MeasurableSet (U n) := (hπ n).measurable (hE n)
  have hV : MeasurableSet V := hτ.measurable hD
  have hStable : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) ∧
      ∀ᶠ n in atTop, p ∈ U n ↔ p ∈ V := by
    filter_upwards [hJoint] with p hp
    refine ⟨hp.1, ?_⟩
    filter_upwards [hp.2] with n hn
    change Setoid.ker (F n (π n p)) = S ↔ Setoid.ker (G (τ p)) = S
    rw [hn]
  have hMass := tendsto_setIntegral_of_ae_eventually_mem_iff P
    (fun _ ↦ measurable_const (a := (1 : ℝ))) hU hV zero_le_one (fun _ _ ↦ by simp)
    (hStable.mono fun _ hp ↦ ⟨tendsto_const_nhds (x := (1 : ℝ)), hp.2⟩)
  have hRU n : P.real (U n) = (μ n).real (E n S) := by
    change P.real (π n ⁻¹' E n S) = _
    rw [← map_measureReal_apply (hπ n).measurable (hE n), (hπ n).map_eq]
  have hRV : P.real V = ν.real (D S) := by
    change P.real (τ ⁻¹' D S) = _
    rw [← map_measureReal_apply hτ.measurable hD, hτ.map_eq]
  have hMass' : Tendsto (fun n ↦ (μ n).real (E n S)) atTop (𝓝 (ν.real (D S))) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one, hRU, hRV] using hMass
  refine ⟨hMass', fun hEligible ↦ ?_⟩
  letI := Fintype.ofFinite (Quotient S)
  have hPos : 0 < ν.real (D S) := by
    rw [show D S = PlanarPoissonSample.nearestPartitionEvent b (Quotient.mk S) Quotient.out from
      (PlanarPoissonSample.nearestPartitionEvent_quotient_eq b S).symm]
    exact (PlanarPoissonSample.real_nearestPartitionEvent_pos_iff b (Quotient.mk S) Quotient.out Quotient.out_eq).mpr hEligible
  refine ⟨hMass'.eventually (Ioi_mem_nhds hPos), ?_, ?_⟩
  · have h := tendsto_conditionedObservationLaw_of_ae_eventually_mem_iff P
      (fun n ↦ (hF n).comp (hπ n).measurable) (hG.comp hτ.measurable) hU hV (hRV.symm ▸ hPos) hStable
    have hSourceLaw n := conditionedObservationLaw_comp_of_measurePreserving (hπ n) (hF n) (hE n)
    have hTargetLaw := conditionedObservationLaw_comp_of_measurePreserving hτ hG hD
    simpa only [U, V, hSourceLaw, hTargetLaw] using h
  · have hD₀ : ν (D S) ≠ 0 := fun hz ↦ hPos.ne' (by simp [measureReal_def, hz])
    rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hD₀, ProbabilityTheory.cond,
      Measure.map_smul _ hG.aemeasurable]
    congr 1
    exact PlanarPoissonSample.map_restrict_law_nearestFamily_eq_stratumMeasure b S

end NHBandPoisson
