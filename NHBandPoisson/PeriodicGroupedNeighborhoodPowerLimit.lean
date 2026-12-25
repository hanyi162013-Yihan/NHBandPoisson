module

public import NHBandPoisson.PeriodicGroupedPowerReadout

/-! The joint limit at finitely many ranks retains the covariance
between powers of the same eigenline. The separated rank neighborhoods
allow the independent spherical comparison with random weights. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2500000 in
theorem tendsto_periodicGroupedNeighborhoodPowerLaw_of_covariance
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n + 1) (L n)))]
    (hL : ∀ n, 4 ≤ L n) (hW : Tendsto W atTop atTop)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {k : ℕ} (q : Fin k → ℕ) (hq : Injective q)
    (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n + 1) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i)
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool)
    (radius : ℕ → ℕ) (hRadius : Tendsto (fun n ↦ 2 * (radius n : ℝ) / (L n : ℝ)) atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, 2 * radius n + 1 ≤ L n)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone I)} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicRankNeighborhoodPowerCovariance p g left (s n) (z n) (r n) (radius n))))
      atTop (𝓝 Q) →
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      (measurable_periodicGroupedNeighborhoodPowerObservation (hH n) p g left (s n) (z n) (r n) (radius n)))
      atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  intro s hCov
  let A n := X × (Fin k → Fin (2 * radius n + 1) → ℝ)
  let U n := (Fin k × Fin (2 * radius n + 1)) → Fin (W n + 1) → ℝ
  let μ n := fullOrientedLineAnchorLaw (W n + 1) (L n)
  let κ n : Measure (U n) := Measure.pi fun _ : Fin k × Fin (2 * radius n + 1) ↦
    sphericalCoordinateShareLaw (W n + 1)
  let M n := fullRankNeighborhoodMasses left (s n) (z n) (r n) (radius n)
  let R n (x : FullAnchorInput (W n + 1) (L n)) : A n := (H n x, M n x)
  have hR n : Measurable (R n) := (hH n).prodMk
    (measurable_fullRankNeighborhoodMasses left (s n) (z n) (r n) (radius n))
  have hRI n U x : R n (unitaryFamilyAnchorInput U x) = R n x :=
    Prod.ext (hHI n U x) (fullRankNeighborhoodMasses_unitary left (s n) (z n) (r n) (radius n) U x)
  let P n := observationLaw (μ n) (hR n)
  let w n (a : A n) := groupedPowerWeights g (rankPowerWeights p g a.2)
  have hw n : Measurable (w n) :=
    measurable_groupedPowerWeights g ((measurable_rankPowerWeights p g).comp measurable_snd)
  have hNorm n : ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1 := by
    have hE : MeasurableSet {a : A n | ∀ i, (∑ j, (w n a i j) ^ 2) = 1} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
        (Finset.measurable_fun_sum _ fun j _ ↦
          (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp (hw n)).pow_const 2)
        measurable_const
    apply (ae_map_iff (hR n).aemeasurable hE).mpr
    filter_upwards [ae_fullRankNeighborhoodMasses_pos (Nat.succ_pos (W n)) (hL n)
      left (s n) (z n) (r n) (radius n)] with x hx
    intro i
    change (∑ j, (groupedPowerWeights g (rankPowerWeights p g (M n x)) i j) ^ 2) = 1
    rw [sum_groupedPowerWeights_sq]
    exact sum_rankPowerWeights_sq p g (M n x) i (hx (g i) 0).ne'
  let C n (a : A n) := (a.1, profilePowerMomentCovariance p (w n a))
  have hC n : Measurable (C n) := measurable_fst.prodMk (measurable_profilePowerMomentCovariance p (hw n))
  have hWeak : Tendsto (fun n ↦ (P n).map (C n)) atTop (𝓝 Q) := by
    apply hCov.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map (hC n) (hR n)).symm
  let D n := coordinateWeightedProfileReadout Prod.fst (w n) (centeredSphericalPowerMomentFluctuation p (W n))
  have hD n : Measurable (D n) := measurable_coordinateWeightedProfileReadout measurable_fst (hw n)
    (continuous_centeredSphericalPowerMomentFluctuation p (W n)).measurable
  let T n := observationLaw (μ n)
    (measurable_periodicGroupedNeighborhoodPowerObservation (hH n) p g left (s n) (z n) (r n) (radius n))
  let T' n := observationLaw ((P n : Measure (A n)).prod (κ n)) (hD n)
  have hLimit : Tendsto T' atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) :=
    tendsto_weightedSphericalPowerMomentJointLaw_of_covariance_family p W hW P
      (fun _ ↦ measurable_fst) hw hNorm hWeak
  have hVariation := eventually_periodicRankNeighborhoodDirectionVariation hRadial hδ hδ'
    (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_le_succ (Nat.zero_le _))
    hL hN hScale z hz q hq r hr left radius hRadius hSmall R hR hRI
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation T T' _ hLimit
  intro ε hε
  filter_upwards [hVariation ε hε] with n hn
  intro B hB
  have hT : (T n : Measure (X × EuclideanSpace ℝ I)) =
      (periodicRankNeighborhoodDirectionLaw left (s n) (z n) (r n) (radius n) (hR n) : Measure _).map (D n) := by
    exact (Measure.map_map (hD n) ((hR n).prodMk
      (measurable_fullRankNeighborhoodShares left (s n) (z n) (r n) (radius n)))).symm
  change |(T n : Measure (X × EuclideanSpace ℝ I)).real B -
    (((P n : Measure (A n)).prod (κ n)).map (D n)).real B| < ε
  rw [hT, map_measureReal_apply (hD n) hB, map_measureReal_apply (hD n) hB]
  exact hn ((D n) ⁻¹' B) ((hD n) hB)

end NHBandPoisson
