module

public import NHBandPoisson.PeriodicGroupedScoreReadout

/-! Separated rank neighborhoods admit the spherical approximation for any
centered block vector with a mean-square Gaussian coupling. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2500000 in
theorem tendsto_periodicGroupedNeighborhoodScoreLaw_of_covariance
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
    (K : GaussianCovarianceCone I) (e : I → ℕ) (g : I → Fin k)
    {B : ∀ n, (Fin (n + 1) → ℝ) → EuclideanSpace ℝ I} (hB : ∀ n, Measurable (B n))
    (hLp : ∀ n i, MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2
      (observationLaw (sphericalCoordinateShareLaw (n + 1)) (hB n) : Measure (EuclideanSpace ℝ I)))
    (hMean : ∀ n i, (∫ x : EuclideanSpace ℝ I, x i ∂
      (observationLaw (sphericalCoordinateShareLaw (n + 1)) (hB n) : Measure (EuclideanSpace ℝ I))) = 0)
    (C : ℕ → ProbabilityMeasure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hC₁ : ∀ n, (C n).map Prod.fst = observationLaw (sphericalCoordinateShareLaw (n + 1)) (hB n))
    (hC₂ : ∀ n, (C n).map Prod.snd = zeroMeanMultivariateGaussianLaw K.val)
    (hMoment : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I,
      ‖x.1 - x.2‖ ^ 2 ∂(C n : Measure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))) atTop (𝓝 0))
    (left : Fin k → Bool)
    (radius : ℕ → ℕ) (hRadius : Tendsto (fun n ↦ 2 * (radius n : ℝ) / (L n : ℝ)) atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, 2 * radius n + 1 ≤ L n)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone I)} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicRankNeighborhoodScoreCovariance K e g left (s n) (z n) (r n) (radius n))))
      atTop (𝓝 Q) →
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      (measurable_periodicGroupedNeighborhoodScoreObservation (hH n) e g (hB (W n)) left (s n) (z n) (r n) (radius n)))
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
  let w n (a : A n) := groupedPowerWeights g (rankPowerWeights e g a.2)
  have hw n : Measurable (w n) :=
    measurable_groupedPowerWeights g ((measurable_rankPowerWeights e g).comp measurable_snd)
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
    change (∑ j, (groupedPowerWeights g (rankPowerWeights e g (M n x)) i j) ^ 2) = 1
    rw [sum_groupedPowerWeights_sq]
    exact sum_rankPowerWeights_sq e g (M n x) i (hx (g i) 0).ne'
  let AMap n (a : A n) := (a.1, profileGaussianCovariance K.val K.property (w n a))
  have hC n : Measurable (AMap n) := measurable_fst.prodMk (measurable_profileGaussianCovariance K.val K.property (hw n))
  have hWeak : Tendsto (fun n ↦ (P n).map (AMap n)) atTop (𝓝 Q) := by
    apply hCov.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map (hC n) (hR n)).symm
  let D n := coordinateWeightedProfileReadout Prod.fst (w n) (B (W n))
  have hD n : Measurable (D n) := measurable_coordinateWeightedProfileReadout measurable_fst (hw n)
    (hB (W n))
  let T n := observationLaw (μ n)
    (measurable_periodicGroupedNeighborhoodScoreObservation (hH n) e g (hB (W n)) left (s n) (z n) (r n) (radius n))
  let T' n := observationLaw ((P n : Measure (A n)).prod (κ n)) (hD n)
  have hLimit : Tendsto T' atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) :=
    tendsto_coordinateWeightedProfileLaw_of_covariance
      (J := fun n ↦ Fin k × Fin (2 * radius n + 1)) K.val K.property
      (fun n ↦ sphericalCoordinateShareLaw (W n + 1)) (fun n ↦ hB (W n))
      (fun n ↦ hLp (W n)) (fun n ↦ hMean (W n)) (C ∘ W)
      (fun n ↦ hC₁ (W n)) (fun n ↦ hC₂ (W n)) (hMoment.comp hW)
      P (fun _ ↦ measurable_fst) hw hNorm hWeak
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
