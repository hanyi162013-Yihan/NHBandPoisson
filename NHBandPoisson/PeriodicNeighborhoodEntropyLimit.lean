module

public import NHBandPoisson.PeriodicNeighborhoodParticipationReadout
public import NHBandPoisson.DependentRowProduct
public import NHBandPoisson.WeightedParticipationFamilyLimits
public import NHBandPoisson.SiteEntropyDeficit

/-! The entropy deficits in disjoint anchor neighborhoods supply
independent Gaussian marks jointly with the full sampled geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

section Readout

variable {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]

def periodicRankNeighborhoodEntropyObservation
    (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) (radius : ℕ)
    (p : FullAnchorInput (W + 1) L) : SampledAnchorProfileJointObservation × (Fin k → ℝ) :=
  (periodicSampledAnchorProfileJointObservation s z p,
    fun i ↦ weightedProductSum (unitBlockPowerWeights 1 (fullRankNeighborhoodMasses left s z r radius p i))
      (centeredSphericalEntropyFluctuation W) (fun j ↦ fullRankNeighborhoodShares left s z r radius p (i, j)))

theorem measurable_periodicRankNeighborhoodEntropyObservation
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) (radius : ℕ) :
    Measurable (periodicRankNeighborhoodEntropyObservation left s z r radius) := by
  unfold periodicRankNeighborhoodEntropyObservation
  apply (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_fun_sum
  intro j _
  have hM := (measurable_pi_apply i).comp (measurable_fullRankNeighborhoodMasses left s z r radius)
  have hU := (measurable_pi_apply (i, j)).comp (measurable_fullRankNeighborhoodShares left s z r radius)
  exact ((measurable_pi_apply j).comp ((measurable_unitBlockPowerWeights 1).comp hM)).mul
    ((continuous_centeredSphericalEntropyFluctuation W).measurable.comp hU)

end Readout

def independentEntropyGaussianLaw (I : Type*) [Fintype I] : ProbabilityMeasure (I → ℝ) :=
  independentZeroMeanGaussianLaw I exponentialEntropyScoreVariance.toNNReal

def BulkPeriodicNeighborhoodEntropyLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ), Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n + 1) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ (left : Fin k → Bool) (radius : ℕ → ℕ),
          Tendsto (fun n ↦ (2 * (radius n : ℝ)) / (L n : ℝ)) atTop (𝓝 0) →
          (∀ᶠ n in atTop, 2 * radius n + 1 ≤ L n) →
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
            fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
          let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
          Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
            (measurable_periodicRankNeighborhoodEntropyObservation left (s n) (z n) (r n) (radius n))) atTop
            (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
              (independentEntropyGaussianLaw (Fin k))))

set_option maxHeartbeats 2400000 in
theorem bulkPeriodicNeighborhoodEntropyLaw_of_jointLaw
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicNeighborhoodEntropyLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz k q hq r hr left radius hRadius hSmall _ _ s
  let X := SampledAnchorProfileJointObservation
  let : MetricSpace X := metrizableSpaceMetric _
  let A n := X × (Fin k → Fin (2 * radius n + 1) → ℝ)
  let U n := (Fin k × Fin (2 * radius n + 1)) → Fin (W n + 1) → ℝ
  let μ n := fullOrientedLineAnchorLaw (W n + 1) (L n)
  let κ n : Measure (U n) := Measure.pi fun _ : Fin k × Fin (2 * radius n + 1) ↦
    sphericalCoordinateShareLaw (W n + 1)
  let H n := periodicSampledAnchorProfileJointObservation (L := L n) (W := W n + 1) (s n) (z n)
  let M n := fullRankNeighborhoodMasses left (s n) (z n) (r n) (radius n)
  let R n (p : FullAnchorInput (W n + 1) (L n)) : A n := (H n p, M n p)
  have hH n : Measurable (H n) := measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)
  have hR n : Measurable (R n) := (hH n).prodMk
    (measurable_fullRankNeighborhoodMasses left (s n) (z n) (r n) (radius n))
  have hRI n U p : R n (unitaryFamilyAnchorInput U p) = R n p := by
    apply Prod.ext
    · exact periodicSampledAnchorProfileJointObservation_unitary (s n) (z n) U p
    · exact fullRankNeighborhoodMasses_unitary left (s n) (z n) (r n) (radius n) U p
  let P n := observationLaw (μ n) (hR n)
  let Q := observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation
  let w n (a : A n) (i : Fin k) := unitBlockPowerWeights 1 (a.2 i)
  have hw n : Measurable (w n) := Measurable.of_eval fun i ↦
    (measurable_unitBlockPowerWeights 1).comp ((measurable_pi_apply i).comp measurable_snd)
  have hNorm n : ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1 := by
    have hE : MeasurableSet {a : A n | ∀ i, (∑ j, (w n a i j) ^ 2) = 1} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
        (Finset.measurable_fun_sum _ fun j _ ↦
          (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp (hw n)).pow_const 2)
        measurable_const
    apply (ae_map_iff (hR n).aemeasurable hE).mpr
    filter_upwards [ae_fullRankNeighborhoodMasses_pos (Nat.succ_pos (W n)) (hL n)
      left (s n) (z n) (r n) (radius n)] with p hp
    intro i
    exact sum_unitBlockPowerWeights_sq 1 (M n p i) (hp i 0).ne'
  have hHLimit : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 Q) := by
    have h0 := hFull δ hδ hδ' (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_le_succ (Nat.zero_le _))
      hL hN hScale z hz
    apply h0.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map measurable_fst (hR n)).symm
  let E n := MeasurableEquiv.curry (Fin k) (Fin (2 * radius n + 1)) (Fin (W n + 1) → ℝ)
  let D n (p : A n × U n) : X × (Fin k → ℝ) :=
    weightedProductFamilyReadout Prod.fst (w n) (centeredSphericalEntropyFluctuation (W n)) (p.1, E n p.2)
  have hD n : Measurable (D n) :=
    (measurable_weightedProductFamilyReadout measurable_fst (hw n)
      ((continuous_centeredSphericalEntropyFluctuation (W n)).measurable)).comp (measurable_id.prodMap (E n).measurable)
  let T n := observationLaw (μ n)
    (measurable_periodicRankNeighborhoodEntropyObservation left (s n) (z n) (r n) (radius n))
  let T' n := observationLaw ((P n : Measure (A n)).prod (κ n)) (hD n)
  have hLimit : Tendsto T' atTop (𝓝 (Q.prod (independentEntropyGaussianLaw (Fin k)))) := by
    have h := tendsto_weightedCenteredScoreFamilyJointLaw W (fun n ↦ 2 * radius n + 1) hW
      (fun n ↦ sphericalCoordinateShareLaw (n + 1)) (fun n ↦ (continuous_centeredSphericalEntropyFluctuation n).measurable)
      exponentialEntropyScoreVariance.toNNReal memLp_id_centeredSphericalEntropyFluctuationLaw_two
      integral_id_centeredSphericalEntropyFluctuationLaw exists_centeredSphericalEntropy_meanSquareCoupling
      P (fun _ ↦ measurable_fst) hHLimit hw hNorm
    apply h.congr
    intro n
    have hMP : MeasurePreserving (E n) (κ n)
        (Measure.pi fun _ : Fin k ↦ blockCoordinateShareLaw (W n + 1) (2 * radius n + 1)) :=
      measurePreserving_curry_const (sphericalCoordinateShareLaw (W n + 1))
    have hP := (MeasurePreserving.id (P n : Measure (A n))).prod hMP
    let J := weightedProductFamilyReadout Prod.fst (w n) (centeredSphericalEntropyFluctuation (W n))
    apply ProbabilityMeasure.toMeasure_injective
    change ((P n : Measure (A n)).prod
      (Measure.pi fun _ : Fin k ↦ blockCoordinateShareLaw (W n + 1) (2 * radius n + 1))).map J =
      ((P n : Measure (A n)).prod (κ n)).map (J ∘ Prod.map id (E n))
    rw [← Measure.map_map (measurable_weightedProductFamilyReadout measurable_fst (hw n)
      ((continuous_centeredSphericalEntropyFluctuation (W n)).measurable)) hP.measurable, hP.map_eq]
  have hVariation := eventually_periodicRankNeighborhoodDirectionVariation hWeak hδ hδ'
    (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_le_succ (Nat.zero_le _))
    hL hN hScale z hz q hq r hr left radius hRadius hSmall R hR hRI
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation T T' _ hLimit
  intro ε hε
  filter_upwards [hVariation ε hε] with n hn
  intro B hB
  have hT : (T n : Measure (X × (Fin k → ℝ))) =
      (periodicRankNeighborhoodDirectionLaw left (s n) (z n) (r n) (radius n) (hR n) : Measure _).map (D n) := by
    exact (Measure.map_map (hD n) ((hR n).prodMk
      (measurable_fullRankNeighborhoodShares left (s n) (z n) (r n) (radius n)))).symm
  change |(T n : Measure (X × (Fin k → ℝ))).real B -
    (((P n : Measure (A n)).prod (κ n)).map (D n)).real B| < ε
  rw [hT, map_measureReal_apply (hD n) hB, map_measureReal_apply (hD n) hB]
  exact hn ((D n) ⁻¹' B) ((hD n) hB)

end NHBandPoisson
