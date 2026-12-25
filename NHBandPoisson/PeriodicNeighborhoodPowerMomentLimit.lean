module

public import NHBandPoisson.PeriodicNeighborhoodParticipationReadout
public import NHBandPoisson.DisjointPowerMomentReadout

/-! Centered site power fluctuations from disjoint anchor neighborhoods
converge to independent Gaussian marks, jointly with the sampled geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

section Readout

variable {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]

def periodicRankNeighborhoodPowerObservation
    (p : Fin k → ℕ) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) (radius : ℕ)
    (x : FullAnchorInput (W + 1) L) : SampledAnchorProfileJointObservation × EuclideanSpace ℝ (Fin k) :=
  coordinateWeightedProfileReadout Prod.fst
    (fun a : SampledAnchorProfileJointObservation × (Fin k → Fin (2 * radius + 1) → ℝ) ↦
      disjointPowerWeights (fun i ↦ unitBlockPowerWeights (p i) (a.2 i)))
    (centeredSphericalPowerMomentFluctuation p W)
    ((periodicSampledAnchorProfileJointObservation s z x, fullRankNeighborhoodMasses left s z r radius x),
      fullRankNeighborhoodShares left s z r radius x)

theorem measurable_periodicRankNeighborhoodPowerObservation
    (p : Fin k → ℕ) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) (radius : ℕ) :
    Measurable (periodicRankNeighborhoodPowerObservation p left s z r radius) := by
  exact (measurable_coordinateWeightedProfileReadout measurable_fst
    (measurable_disjointPowerWeights (Measurable.of_eval fun i ↦
      (measurable_unitBlockPowerWeights (p i)).comp ((measurable_pi_apply i).comp measurable_snd)))
    (continuous_centeredSphericalPowerMomentFluctuation p W).measurable).comp
    (((measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
      (measurable_fullRankNeighborhoodMasses left s z r radius)).prodMk
        (measurable_fullRankNeighborhoodShares left s z r radius))

theorem periodicRankNeighborhoodPowerObservation_apply
    (p : Fin k → ℕ) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) (radius : ℕ)
    (x : FullAnchorInput (W + 1) L) (i : Fin k) :
    (periodicRankNeighborhoodPowerObservation p left s z r radius x).2 i =
      ∑ j, unitBlockPowerWeights (p i) (fullRankNeighborhoodMasses left s z r radius x i) j *
        centeredSphericalPowerCoordinate W (p i) (fullRankNeighborhoodShares left s z r radius x (i, j)) := by
  exact coordinateWeightedProductSum_disjoint_apply _ _ _ _

end Readout

def BulkPeriodicNeighborhoodPowerMomentLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ), Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n + 1) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ (p : Fin k → ℕ) (left : Fin k → Bool) (radius : ℕ → ℕ),
          Tendsto (fun n ↦ (2 * (radius n : ℝ)) / (L n : ℝ)) atTop (𝓝 0) →
          (∀ᶠ n in atTop, 2 * radius n + 1 ≤ L n) →
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
            fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
          let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
          Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
            (measurable_periodicRankNeighborhoodPowerObservation p left (s n) (z n) (r n) (radius n))) atTop
            (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
              (zeroMeanMultivariateGaussianLaw (disjointPowerMomentCovariance p).val)))

set_option maxHeartbeats 2400000 in
theorem bulkPeriodicNeighborhoodPowerMomentLaw_of_jointLaw
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicNeighborhoodPowerMomentLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz k q hq r hr p left radius hRadius hSmall _ _ s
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
  let w n (a : A n) (i : Fin k) := unitBlockPowerWeights (p i) (a.2 i)
  have hw n : Measurable (w n) := Measurable.of_eval fun i ↦
    (measurable_unitBlockPowerWeights (p i)).comp ((measurable_pi_apply i).comp measurable_snd)
  have hNorm n : ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1 := by
    have hE : MeasurableSet {a : A n | ∀ i, (∑ j, (w n a i j) ^ 2) = 1} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
        (Finset.measurable_fun_sum _ fun j _ ↦
          (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp (hw n)).pow_const 2)
        measurable_const
    apply (ae_map_iff (hR n).aemeasurable hE).mpr
    filter_upwards [ae_fullRankNeighborhoodMasses_pos (Nat.succ_pos (W n)) (hL n)
      left (s n) (z n) (r n) (radius n)] with pInput hp
    intro i
    exact sum_unitBlockPowerWeights_sq (p i) (M n pInput i) (hp i 0).ne'
  have hHLimit : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 Q) := by
    have h0 := hFull δ hδ hδ' (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_le_succ (Nat.zero_le _))
      hL hN hScale z hz
    apply h0.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map measurable_fst (hR n)).symm
  let D n := coordinateWeightedProfileReadout Prod.fst
    (fun a : A n ↦ disjointPowerWeights (w n a)) (centeredSphericalPowerMomentFluctuation p (W n))
  have hD n : Measurable (D n) := measurable_coordinateWeightedProfileReadout measurable_fst
    (measurable_disjointPowerWeights (hw n)) (continuous_centeredSphericalPowerMomentFluctuation p (W n)).measurable
  let T n := observationLaw (μ n)
    (measurable_periodicRankNeighborhoodPowerObservation p left (s n) (z n) (r n) (radius n))
  let T' n := observationLaw ((P n : Measure (A n)).prod (κ n)) (hD n)
  have hLimit : Tendsto T' atTop
      (𝓝 (Q.prod (zeroMeanMultivariateGaussianLaw (disjointPowerMomentCovariance p).val))) :=
    tendsto_disjointSphericalPowerMomentJointLaw p W hW P (fun _ ↦ measurable_fst) hw hNorm hHLimit
  have hVariation := eventually_periodicRankNeighborhoodDirectionVariation hWeak hδ hδ'
    (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_le_succ (Nat.zero_le _))
    hL hN hScale z hz q hq r hr left radius hRadius hSmall R hR hRI
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation T T' _ hLimit
  intro ε hε
  filter_upwards [hVariation ε hε] with n hn
  intro B hB
  have hT : (T n : Measure (X × EuclideanSpace ℝ (Fin k))) =
      (periodicRankNeighborhoodDirectionLaw left (s n) (z n) (r n) (radius n) (hR n) : Measure _).map (D n) := by
    exact (Measure.map_map (hD n) ((hR n).prodMk
      (measurable_fullRankNeighborhoodShares left (s n) (z n) (r n) (radius n)))).symm
  change |(T n : Measure (X × EuclideanSpace ℝ (Fin k))).real B -
    (((P n : Measure (A n)).prod (κ n)).map (D n)).real B| < ε
  rw [hT, map_measureReal_apply (hD n) hB, map_measureReal_apply (hD n) hB]
  exact hn ((D n) ⁻¹' B) ((hD n) hB)

end NHBandPoisson
