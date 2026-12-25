module

public import NHBandPoisson.RandomProfilePowerMomentLimit
public import NHBandPoisson.CompactSecondMarginalSubsequence

/-! Profile-induced covariance matrices lie in a compact box. If only
the geometric marginal converges, joint Gaussian-mixture subsequences
still exist. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def gaussianCovarianceEntryBox (bounds : Matrix I I ℝ) : Set (GaussianCovarianceCone I) :=
  {K | ∀ i j, |K.val i j| ≤ |bounds i j|}

theorem isCompact_gaussianCovarianceEntryBox (bounds : Matrix I I ℝ) :
    IsCompact (gaussianCovarianceEntryBox bounds) := by
  let B : Set (Matrix I I ℝ) := univ.pi fun i ↦ univ.pi fun j ↦ Icc (-|bounds i j|) |bounds i j|
  have hB : IsCompact B := isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ isCompact_Icc
  have hEq : gaussianCovarianceEntryBox bounds = Subtype.val ⁻¹' B := by
    ext K
    change (∀ i j, |K.val i j| ≤ |bounds i j|) ↔
      (K.val : I → I → ℝ) ∈ univ.pi (fun i ↦ univ.pi (fun j ↦ Icc (-|bounds i j|) |bounds i j|))
    constructor
    · intro h
      apply Set.mem_pi.mpr
      intro i _
      apply Set.mem_pi.mpr
      intro j _
      exact abs_le.mp (h i j)
    · intro h i j
      exact abs_le.mpr (Set.mem_pi.mp (Set.mem_pi.mp h i (mem_univ i)) j (mem_univ j))
  rw [hEq]
  exact Matrix.posSemidef_is_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hB

theorem profilePowerMomentCovariance_mem_entryBox {J : Type*} [Fintype J]
    (p : I → ℕ) (w : I → J → ℝ) (hw : ∀ i, (∑ j, (w i j) ^ 2) = 1) :
    profilePowerMomentCovariance p w ∈ gaussianCovarianceEntryBox (sphericalPowerMomentCovariance p) := by
  intro i k
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w i) (w k)
  rw [hw i, hw k, one_mul] at h
  have hAbs : |∑ j, w i j * w k j| ≤ 1 := abs_le_of_sq_le_sq (by simpa only [one_pow] using h) zero_le_one
  change |sphericalPowerMomentCovariance p i k * ∑ j, w i j * w k j| ≤ _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hAbs (abs_nonneg _)).trans_eq (mul_one _)

set_option maxHeartbeats 1900000 in
theorem exists_profilePowerMomentCovariance_jointSubsequence {A : ℕ → Type*} {X : Type*}
    [∀ n, MeasurableSpace (A n)] [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (L : ℕ → ℕ) (P : ∀ n, ProbabilityMeasure (A n))
    {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    {w : ∀ n, A n → I → Fin (L n) → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1)
    {H : ProbabilityMeasure X} (hWeak : Tendsto (fun n ↦ (P n).map (R n)) atTop (𝓝 H)) :
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone I)),
      StrictMono t ∧ Q.map Prod.fst = H ∧
      Tendsto (fun n ↦ (P (t n)).map (fun a ↦ (R (t n) a, profilePowerMomentCovariance p (w (t n) a))))
        atTop (𝓝 Q) := by
  let S n (a : A n) := (R n a, profilePowerMomentCovariance p (w n a))
  let U n := (P n).map (S n)
  have hS n : Measurable (S n) := (hR n).prodMk (measurable_profilePowerMomentCovariance p (hw n))
  have hFst n : (U n).map Prod.fst = (P n).map (R n) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_fst (hS n)
  let K := gaussianCovarianceEntryBox (sphericalPowerMomentCovariance p)
  have hK : IsCompact K := isCompact_gaussianCovarianceEntryBox _
  have hSupp n : ∀ᵐ z ∂(U n : Measure (X × GaussianCovarianceCone I)), z.2 ∈ K := by
    apply (ae_map_iff (hS n).aemeasurable (measurable_snd hK.isClosed.measurableSet)).mpr
    exact (hNorm n).mono fun a ha ↦ profilePowerMomentCovariance_mem_entryBox p (w n a) ha
  exact exists_probabilityMeasure_prod_subsequence_of_compact_snd U H
    (by simpa only [hFst] using hWeak) K hK hSupp

theorem exists_weightedSphericalPowerMomentJointLaw_subsequence {A : ℕ → Type*} {X : Type*}
    [∀ n, MeasurableSpace (A n)] [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (P : ∀ n, ProbabilityMeasure (A n))
    {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    {w : ∀ n, A n → I → Fin (L n) → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1)
    {H : ProbabilityMeasure X} (hWeak : Tendsto (fun n ↦ (P n).map (R n)) atTop (𝓝 H)) :
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone I)),
      StrictMono t ∧ Q.map Prod.fst = H ∧
      Tendsto (fun n ↦ observationLaw ((P (t n) : Measure (A (t n))).prod
        (blockCoordinateShareLaw (N (t n) + 1) (L (t n))))
        (measurable_coordinateWeightedProfileReadout (hR (t n)) (hw (t n))
          (continuous_centeredSphericalPowerMomentFluctuation p (N (t n))).measurable))
        atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  obtain ⟨t, Q, ht, hQ, hJoint⟩ := exists_profilePowerMomentCovariance_jointSubsequence p L P hR hw hNorm hWeak
  exact ⟨t, Q, ht, hQ, tendsto_weightedSphericalPowerMomentJointLaw_of_covariance p (N ∘ t) (L ∘ t)
    (hN.comp ht.tendsto_atTop) (fun n ↦ P (t n)) (fun n ↦ hR (t n)) (fun n ↦ hw (t n))
    (fun n ↦ hNorm (t n)) hJoint⟩

end NHBandPoisson
