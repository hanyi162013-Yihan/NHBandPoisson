module

public import NHBandPoisson.EigenlineSitePowerMomentLimit
public import NHBandPoisson.ProfileCovarianceCompactness

/-! Whenever the sampled geometry converges, the eigenline power marks
admit Gaussian-mixture limits along subsequences without an extra
covariance convergence assumption. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I]

def EigenlineSitePowerMomentSubsequenceLimit (p : I → ℕ) (N L : ℕ → ℕ)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n))) : Prop :=
  ∀ {X : Type v} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X],
    ∀ {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n)) {H : ProbabilityMeasure X},
      Tendsto (fun n ↦ (M n).map (R n ∘ spectralAndBlockMasses)) atTop (𝓝 H) →
      ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone I)),
        StrictMono t ∧ Q.map Prod.fst = H ∧
        Tendsto (fun n ↦ observationLaw (M (t n) : Measure (EigenpairMark (N (t n) + 1) (L (t n))))
          (((hR (t n)).comp measurable_spectralAndBlockMasses).prodMk
            ((measurable_markedSitePowerMomentVector p (N (t n))).comp measurable_snd)))
          atTop (𝓝 (gaussianCovarianceMarkedLaw Q))

set_option maxHeartbeats 1750000 in
theorem eigenlineSitePowerMomentSubsequenceLimit_of_joint (p : I → ℕ) (N L : ℕ → ℕ)
    (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ e ∂(M n : Measure (EigenpairMark (N n + 1) (L n))), ∀ b, markedBlockMass e.2 b ≠ 0)
    (hJoint : ∀ t : ℕ → ℕ, StrictMono t →
      EigenlineSitePowerMomentJointLimit.{u, v} p (N ∘ t) (L ∘ t) (fun n ↦ M (t n))) :
    EigenlineSitePowerMomentSubsequenceLimit.{u, v} p N L M := by
  intro X _ _ _ _ _ R hR H hWeak
  let w n (e : EigenpairMark (N n + 1) (L n)) (i : I) := unitBlockPowerWeights (p i) (markedBlockMass e.2)
  have hw n : Measurable (w n) := Measurable.of_eval fun i ↦ (measurable_unitBlockPowerWeights (p i)).comp
    ((Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable).comp measurable_snd)
  have hNorm n : ∀ᵐ e ∂(M n : Measure (EigenpairMark (N n + 1) (L n))), ∀ i,
      (∑ b, (w n e i b) ^ 2) = 1 := (hMass n).mono fun e he i ↦
    sum_unitBlockPowerWeights_sq (p i) (markedBlockMass e.2) (he ⟨0, hL n⟩)
  obtain ⟨t, Q, ht, hQ, hT⟩ := exists_profilePowerMomentCovariance_jointSubsequence p L M
    (fun n ↦ (hR n).comp measurable_spectralAndBlockMasses) hw hNorm hWeak
  exact ⟨t, Q, ht, hQ, hJoint t ht (X := X) (fun n ↦ hR (t n)) hT⟩

theorem eigenlineSitePowerMomentSubsequenceLimit_ringConditioned (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 4 ≤ L n)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, rightEigenpairIntensity (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsProbabilityMeasure (rightEigenpairIntensity (N n + 1) (L n)) :=
      fun n ↦ isProbabilityMeasure_rightEigenpairIntensity (Nat.succ_pos _) (by have := hL n; omega)
    EigenlineSitePowerMomentSubsequenceLimit.{u, v} p N L
      (fun n ↦ conditionedEigenpairGeometryLaw (rightEigenpairIntensity (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  apply eigenlineSitePowerMomentSubsequenceLimit_of_joint.{u, v} p N L (fun n ↦ by have := hL n; omega)
  · intro n
    exact cond_absolutelyContinuous.ae_le ((ae_rightEigenpairIntensity_positiveBlockProjector
      (Nat.succ_pos _) (hL n)).mono fun _ h b ↦ (h.2 b).ne')
  · intro t ht
    exact eigenlineSitePowerMomentJointLimit_ringConditioned.{u, v} p (N ∘ t) (L ∘ t) (hN.comp ht.tendsto_atTop)
      (fun n ↦ hL (t n)) (fun n ↦ E (t n)) (fun n ↦ hE (t n)) (fun n ↦ hPos (t n))

theorem eigenlineSitePowerMomentSubsequenceLimit_openConditioned (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, openRightEigenpairCountingMeasure (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsFiniteMeasure (openRightEigenpairCountingMeasure (N n + 1) (L n)) := fun n ↦ by
      unfold openRightEigenpairCountingMeasure
      infer_instance
    EigenlineSitePowerMomentSubsequenceLimit.{u, v} p N L
      (fun n ↦ conditionedEigenpairGeometryLaw (openRightEigenpairCountingMeasure (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  apply eigenlineSitePowerMomentSubsequenceLimit_of_joint.{u, v} p N L hL
  · intro n
    exact cond_absolutelyContinuous.ae_le ((ae_openRightEigenpairCountingMeasure_positiveBlockProjector
      (Nat.succ_pos _)).mono fun _ h b ↦ (h.2 b).ne')
  · intro t ht
    exact eigenlineSitePowerMomentJointLimit_openConditioned.{u, v} p (N ∘ t) (L ∘ t) (hN.comp ht.tendsto_atTop)
      (fun n ↦ hL (t n)) (fun n ↦ E (t n)) (fun n ↦ hE (t n)) (fun n ↦ hPos (t n))

end NHBandPoisson
