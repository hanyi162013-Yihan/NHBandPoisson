module

public import NHBandPoisson.SiteEntropyDeficit

/-! The entropy fluctuation is an independent Gaussian mark for a
sampled eigenline jointly with any convergent observation of its geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def EigenlineSiteEntropyJointLimit (N L : ℕ → ℕ)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n))) : Prop :=
  ∀ {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X],
    ∀ {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n)) {Q : ProbabilityMeasure X},
      Tendsto (fun n ↦ (M n).map (R n ∘ spectralAndBlockMasses)) atTop (𝓝 Q) →
      Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_centeredMarkedSiteEntropyFluctuation (N n)).comp measurable_snd)))
        atTop (𝓝 (Q.prod sphericalEntropyGaussianLaw))

set_option maxHeartbeats 1500000 in
theorem eigenlineSiteEntropyJointLimit_of_shareLaw
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    (hShare : ∀ n, (M n : Measure (EigenpairMark (N n + 1) (L n))).map
        (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((M n : Measure (EigenpairMark (N n + 1) (L n))).map spectralAndBlockMasses).prod (blockCoordinateShareLaw (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ p ∂(M n : Measure (EigenpairMark (N n + 1) (L n))), ∀ b, markedBlockMass p.2 b ≠ 0) :
    EigenlineSiteEntropyJointLimit N L M := by
  intro X _ _ _ _ R hR Q hWeak
  let A n := ℂ × (Fin (L n) → ℝ)
  let P n := (M n).map spectralAndBlockMasses
  let w n (q : A n) := unitBlockPowerWeights 1 q.2
  have hw n : Measurable (w n) := (measurable_unitBlockPowerWeights 1).comp measurable_snd
  have hWeak' : Tendsto (fun n ↦ (P n).map (R n)) atTop (𝓝 Q) := by
    apply hWeak.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map (hR n) measurable_spectralAndBlockMasses).symm
  have hNorm n : ∀ᵐ q ∂(P n : Measure (A n)), (∑ b, (w n q b) ^ 2) = 1 := by
    filter_upwards [ae_profile_squareSum_ne_zero_of_mass (N n) (hL n)
      (M n : Measure (EigenpairMark (N n + 1) (L n))) (hMass n)] with q hq
    have h : ∃ b, q.2 b ≠ 0 := by
      by_contra! h
      exact hq (by simp [h])
    obtain ⟨b, hb⟩ := h
    exact sum_unitBlockPowerWeights_sq 1 q.2 hb
  have h := tendsto_weightedSphericalEntropyJointLaw N L hN P hR hWeak' hw hNorm
  apply h.congr
  intro n
  let J (p : EigenpairMark (N n + 1) (L n)) := (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)
  let F := weightedProductReadout (R n) (w n) (centeredSphericalEntropyFluctuation (N n))
  have hJ : Measurable J :=
    measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hF : Measurable F := measurable_weightedProductReadout (hR n) (hw n)
    (continuous_centeredSphericalEntropyFluctuation (N n)).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change (((M n : Measure (EigenpairMark (N n + 1) (L n))).map spectralAndBlockMasses).prod
      (blockCoordinateShareLaw (N n + 1) (L n))).map F =
    (M n : Measure (EigenpairMark (N n + 1) (L n))).map (F ∘ J)
  rw [← hShare n, Measure.map_map hF hJ]

theorem eigenlineSiteEntropyJointLimit_conditioned_of_shareLaw
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (μ : ∀ n, Measure (EigenpairMark (N n + 1) (L n))) [∀ n, IsFiniteMeasure (μ n)]
    (hShare : ∀ n, (μ n).map (fun e ↦ (spectralAndBlockMasses e, eigenlineCoordinateShares e.2)) =
      ((μ n).map spectralAndBlockMasses).prod (blockCoordinateShareLaw (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ e ∂μ n, ∀ b, markedBlockMass e.2 b ≠ 0)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, μ n (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    EigenlineSiteEntropyJointLimit N L (fun n ↦ conditionedEigenpairGeometryLaw (μ n) (E n) (hPos n)) :=
  eigenlineSiteEntropyJointLimit_of_shareLaw N L hN hL _
    (fun n ↦ map_conditionedEigenpairGeometryLaw_blockCoordinateShares (μ n) (hShare n) (hE n) (hPos n))
    (fun n ↦ cond_absolutelyContinuous.ae_le (hMass n))

theorem eigenlineSiteEntropyJointLimit_ringConditioned
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 4 ≤ L n)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, rightEigenpairIntensity (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsProbabilityMeasure (rightEigenpairIntensity (N n + 1) (L n)) :=
      fun n ↦ isProbabilityMeasure_rightEigenpairIntensity (Nat.succ_pos _) (by have := hL n; omega)
    EigenlineSiteEntropyJointLimit N L
      (fun n ↦ conditionedEigenpairGeometryLaw (rightEigenpairIntensity (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  exact eigenlineSiteEntropyJointLimit_conditioned_of_shareLaw N L hN (fun n ↦ by have := hL n; omega) _
    (fun n ↦ map_rightEigenpairIntensity_blockCoordinateShares (Nat.succ_pos _) (hL n))
    (fun n ↦ (ae_rightEigenpairIntensity_positiveBlockProjector (Nat.succ_pos _) (hL n)).mono
      fun _ h b ↦ (h.2 b).ne') E hE hPos

theorem eigenlineSiteEntropyJointLimit_openConditioned
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, openRightEigenpairCountingMeasure (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsFiniteMeasure (openRightEigenpairCountingMeasure (N n + 1) (L n)) := fun n ↦ by
      unfold openRightEigenpairCountingMeasure
      infer_instance
    EigenlineSiteEntropyJointLimit N L
      (fun n ↦ conditionedEigenpairGeometryLaw (openRightEigenpairCountingMeasure (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  exact eigenlineSiteEntropyJointLimit_conditioned_of_shareLaw N L hN hL _
    (fun _ ↦ map_openRightEigenpairCountingMeasure_blockCoordinateShares (Nat.succ_pos _))
    (fun _ ↦ (ae_openRightEigenpairCountingMeasure_positiveBlockProjector (Nat.succ_pos _)).mono
      fun _ h b ↦ (h.2 b).ne') E hE hPos

end NHBandPoisson
