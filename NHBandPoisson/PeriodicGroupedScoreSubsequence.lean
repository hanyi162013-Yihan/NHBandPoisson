module

public import NHBandPoisson.PeriodicGroupedFullScoreLimit
public import NHBandPoisson.GroupedPowerCovarianceSupport

/-! Weak convergence of the observed geometry suffices to extract
joint block-score subsequences with compact, rank-separated covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem profileGaussianCovariance_mem_entryBox {J : Type*} [Fintype J]
    (B : GaussianCovarianceCone I) (w : I → J → ℝ) (hw : ∀ i, (∑ j, (w i j) ^ 2) = 1) :
    profileGaussianCovariance B.val B.property w ∈ gaussianCovarianceEntryBox B.val := by
  intro i k
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w i) (w k)
  rw [hw i, hw k, one_mul] at h
  have hAbs : |∑ j, w i j * w k j| ≤ 1 := abs_le_of_sq_le_sq (by simpa only [one_pow] using h) zero_le_one
  change |B.val i k * ∑ j, w i j * w k j| ≤ _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hAbs (abs_nonneg _)).trans_eq (mul_one _)

theorem ae_periodicRankFullScoreCovariance_mem_entryBox
    {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))] (hL : 4 ≤ L)
    (B : GaussianCovarianceCone I) (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) :
    ∀ᵐ x ∂fullOrientedLineAnchorLaw (W + 1) L,
      periodicRankFullScoreCovariance B p g left s z r x ∈
        gaussianCovarianceEntryBox B.val := by
  have h := ae_familyLineAnchorLaw_has_positiveBlockVectors (Nat.succ_pos W) hL
    (fun j : OrientedLineLabels (W + 1) L ↦ j.1) (select := fun j _ ↦ j.2) (fun _ ↦ measurable_const)
  filter_upwards [h] with x hx
  apply profileGaussianCovariance_mem_entryBox
  intro i
  rw [sum_groupedPowerWeights_sq]
  let j : OrientedLineLabels (W + 1) L :=
    (left (g i), periodicRadialRankLineIndex (left (g i)) s z (r (g i)) x.1)
  obtain ⟨v, hv, hMass⟩ := hx j
  have hPos : 0 < periodicRankFullPowerMasses left s z r x (g i) 0 := by
    change 0 < markedBlockMass (indexedOrientedEigenpair j.1 j.2 x.1).2 0
    rw [hv, markedBlockMass_lineProjector]
    exact hMass 0
  exact sum_rankPowerWeights_sq p g (periodicRankFullPowerMasses left s z r x) i hPos.ne'

set_option maxHeartbeats 2500000 in
theorem exists_periodicGroupedFullScoreLaw_subsequence
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n + 1) (L n)))]
    (hL : ∀ n, 4 ≤ L n) (hW : Tendsto W atTop atTop)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {k : ℕ} (q : Fin k → ℕ) (hq : Injective q)
    (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n + 1) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i)
    (A : GaussianCovarianceCone I) (e : I → ℕ) (he : ∀ i, e i ≠ 0) (g : I → Fin k)
    {B : ∀ n, (Fin (n + 1) → ℝ) → EuclideanSpace ℝ I} (hB : ∀ n, Measurable (B n))
    (hBdd : ∀ n i u, (∀ j, u j ∈ Icc (0 : ℝ) 1) → |B n u i| ≤ 4 * (((n + 1 : ℕ) : ℝ)) ^ (e i + 2))
    (hLp : ∀ n i, MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2
      (observationLaw (sphericalCoordinateShareLaw (n + 1)) (hB n) : Measure (EuclideanSpace ℝ I)))
    (hMean : ∀ n i, (∫ x : EuclideanSpace ℝ I, x i ∂
      (observationLaw (sphericalCoordinateShareLaw (n + 1)) (hB n) : Measure (EuclideanSpace ℝ I))) = 0)
    (C : ℕ → ProbabilityMeasure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hC₁ : ∀ n, (C n).map Prod.fst = observationLaw (sphericalCoordinateShareLaw (n + 1)) (hB n))
    (hC₂ : ∀ n, (C n).map Prod.snd = zeroMeanMultivariateGaussianLaw A.val)
    (hMoment : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I,
      ‖x.1 - x.2‖ ^ 2 ∂(C n : Measure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))) atTop (𝓝 0))
    (left : Fin k → Bool)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {P : ProbabilityMeasure X} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n)) (hH n)) atTop (𝓝 P) →
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone I)),
      StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ xy ∂(Q : Measure (X × GaussianCovarianceCone I)), xy.2 ∈ covarianceSeparatingGroups g) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        ((hH (t n)).prodMk
          (measurable_periodicRankFullScoreCovariance A e g left (s (t n)) (z (t n)) (r (t n))))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        (measurable_periodicGroupedFullScoreObservation (hH (t n)) e g
          (hB (W (t n))) left (s (t n)) (z (t n)) (r (t n))))
        atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  intro s hWeak
  let μ n := fullOrientedLineAnchorLaw (W n + 1) (L n)
  let KFull n := periodicRankFullScoreCovariance A e g left (s n) (z n) (r n)
  let D n x := (H n x, KFull n x)
  have hD n : Measurable (D n) := (hH n).prodMk (measurable_periodicRankFullScoreCovariance _ _ _ _ _ _ _)
  let T n := observationLaw (μ n) (hD n)
  have hFirst : Tendsto (fun n ↦ (T n).map Prod.fst) atTop (𝓝 P) := by
    apply hWeak.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map measurable_fst (hD n)).symm
  let K := gaussianCovarianceEntryBox A.val ∩ covarianceSeparatingGroups g
  have hK : IsCompact K := (isCompact_gaussianCovarianceEntryBox _).inter_right (isClosed_covarianceSeparatingGroups g)
  have hSupp n : ∀ᵐ a ∂(T n : Measure (X × GaussianCovarianceCone I)), a.2 ∈ K := by
    apply (ae_map_iff (hD n).aemeasurable (measurable_snd hK.isClosed.measurableSet)).mpr
    filter_upwards [ae_periodicRankFullScoreCovariance_mem_entryBox (hL n)
      A e g left (s n) (z n) (r n)] with x hx
    refine ⟨hx, ?_⟩
    intro i j h
    change (periodicRankFullScoreCovariance A
      e g left (s n) (z n) (r n) x).val i j = 0
    rw [periodicRankFullScoreCovariance, groupedScoreCovariance_apply, ite_eq_right h]
  obtain ⟨t, Q, ht, hP, hConv⟩ := exists_probabilityMeasure_prod_subsequence_of_compact_snd T P hFirst K hK hSupp
  have hQ := ae_mem_closed_of_tendsto_probabilityMeasure (hK.isClosed.preimage continuous_snd)
    hConv (fun n ↦ hSupp (t n))
  have ht' := ht.tendsto_atTop
  letI : ∀ n, NeZero ((L ∘ t) n) := fun n ↦ inferInstanceAs (NeZero (L (t n)))
  letI : ∀ n, NeZero (Fintype.card (Site ((W ∘ t) n + 1) ((L ∘ t) n))) := fun n ↦
    inferInstanceAs (NeZero (Fintype.card (Site (W (t n) + 1) (L (t n)))))
  refine ⟨t, Q, ht, hP, hQ.mono (fun _ hx ↦ hx.2), hConv, ?_⟩
  exact tendsto_periodicGroupedFullScoreLaw_of_covariance hRadial hCoupling hLower hδ hδ'
    (W ∘ t) (L ∘ t) (fun n ↦ hL (t n)) (hW.comp ht') (hN.comp ht') (hScale.comp ht')
    (z ∘ t) (fun n ↦ hz (t n)) q hq (fun n ↦ r (t n)) (ht'.eventually hr)
    A e he g hB hBdd hLp hMean C hC₁ hC₂ hMoment left (fun n ↦ hH (t n)) (fun n ↦ hHI (t n)) hConv

end NHBandPoisson
