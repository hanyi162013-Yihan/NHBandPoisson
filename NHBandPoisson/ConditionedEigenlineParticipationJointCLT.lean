module

public import NHBandPoisson.EigenlineParticipationJointCLT

/-! The joint Gaussian participation limit is stable under arbitrary
positive-probability conditioning on the sampled eigenvalue and profile. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def conditionedEigenpairGeometryLaw {W L : ℕ} (μ : Measure (EigenpairMark W L)) [IsFiniteMeasure μ]
    (E : Set (ℂ × (Fin L → ℝ))) (hPos : μ (spectralAndBlockMasses ⁻¹' E) ≠ 0) :
    ProbabilityMeasure (EigenpairMark W L) :=
  ⟨cond μ (spectralAndBlockMasses ⁻¹' E), cond_isProbabilityMeasure hPos⟩

theorem map_conditionedEigenpairGeometryLaw_blockCoordinateShares {W L : ℕ}
    (μ : Measure (EigenpairMark W L)) [IsFiniteMeasure μ]
    (hShare : μ.map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L))
    {E : Set (ℂ × (Fin L → ℝ))} (hE : MeasurableSet E)
    (hPos : μ (spectralAndBlockMasses ⁻¹' E) ≠ 0) :
    let M := (conditionedEigenpairGeometryLaw μ E hPos : Measure (EigenpairMark W L))
    M.map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (M.map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L) := by
  intro M
  have hMP : MeasurePreserving spectralAndBlockMasses μ (μ.map spectralAndBlockMasses) :=
    ⟨measurable_spectralAndBlockMasses, rfl⟩
  have h := map_cond_eigenpairMeasure_blockCoordinateShares_of_map μ hShare hE
  change (cond μ (spectralAndBlockMasses ⁻¹' E)).map
    (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
    ((cond μ (spectralAndBlockMasses ⁻¹' E)).map spectralAndBlockMasses).prod
      (blockCoordinateShareLaw W L)
  rw [cond_map_of_measurePreserving hMP hE]
  exact h

def CenteredEigenlineParticipationJointLimit (N L : ℕ → ℕ)
    (M : (n : ℕ) → ProbabilityMeasure (EigenpairMark (N n + 1) (L n))) : Prop :=
  ∀ {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X],
    ∀ {R : (n : ℕ) → (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
      {Q : ProbabilityMeasure X},
      Tendsto (fun n ↦ (M n).map (R n ∘ spectralAndBlockMasses)) atTop (𝓝 Q) →
      Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_centeredMarkedSiteParticipation (N n)).comp measurable_snd)))
        atTop (𝓝 (Q.prod participationGaussianLaw))

set_option maxHeartbeats 1450000 in
theorem centeredEigenlineParticipationJointLimit_conditioned_of_shareLaw
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (μ : (n : ℕ) → Measure (EigenpairMark (N n + 1) (L n))) [∀ n, IsFiniteMeasure (μ n)]
    (hShare : ∀ n, (μ n).map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((μ n).map spectralAndBlockMasses).prod (blockCoordinateShareLaw (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ p ∂μ n, ∀ b, markedBlockMass p.2 b ≠ 0)
    (E : (n : ℕ) → Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, μ n (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    CenteredEigenlineParticipationJointLimit N L (fun n ↦ conditionedEigenpairGeometryLaw (μ n) (E n) (hPos n)) := by
  intro X _ _ _ _ R hR Q hWeak
  let M n := conditionedEigenpairGeometryLaw (μ n) (E n) (hPos n)
  have hCond n : (M n : Measure (EigenpairMark (N n + 1) (L n))).map
      (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((M n : Measure (EigenpairMark (N n + 1) (L n))).map spectralAndBlockMasses).prod
        (blockCoordinateShareLaw (N n + 1) (L n)) := by
    exact map_conditionedEigenpairGeometryLaw_blockCoordinateShares (μ n) (hShare n) (hE n) (hPos n)
  have hPosMass n : ∀ᵐ p ∂(M n : Measure (EigenpairMark (N n + 1) (L n))),
      ∀ b, markedBlockMass p.2 b ≠ 0 :=
    cond_absolutelyContinuous.ae_le (hMass n)
  exact tendsto_centeredMarkedSiteParticipationJointLaw_of_shareLaw N L hN hL M hCond hPosMass hR hWeak

theorem centeredEigenlineParticipationJointLimit_ringConditioned
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 4 ≤ L n)
    (E : (n : ℕ) → Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, rightEigenpairIntensity (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsProbabilityMeasure (rightEigenpairIntensity (N n + 1) (L n)) :=
      fun n ↦ isProbabilityMeasure_rightEigenpairIntensity (Nat.succ_pos _) (by have := hL n; omega)
    CenteredEigenlineParticipationJointLimit N L
      (fun n ↦ conditionedEigenpairGeometryLaw (rightEigenpairIntensity (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  exact centeredEigenlineParticipationJointLimit_conditioned_of_shareLaw N L hN (fun n ↦ by have := hL n; omega) _
    (fun n ↦ map_rightEigenpairIntensity_blockCoordinateShares (Nat.succ_pos _) (hL n))
    (fun n ↦ (ae_rightEigenpairIntensity_positiveBlockProjector (Nat.succ_pos _) (hL n)).mono
      fun _ h b ↦ (h.2 b).ne') E hE hPos

theorem centeredEigenlineParticipationJointLimit_openConditioned
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (E : (n : ℕ) → Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, openRightEigenpairCountingMeasure (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsFiniteMeasure (openRightEigenpairCountingMeasure (N n + 1) (L n)) := fun n ↦ by
      unfold openRightEigenpairCountingMeasure
      infer_instance
    CenteredEigenlineParticipationJointLimit N L
      (fun n ↦ conditionedEigenpairGeometryLaw (openRightEigenpairCountingMeasure (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  exact centeredEigenlineParticipationJointLimit_conditioned_of_shareLaw N L hN hL _
    (fun _ ↦ map_openRightEigenpairCountingMeasure_blockCoordinateShares (Nat.succ_pos _))
    (fun _ ↦ (ae_openRightEigenpairCountingMeasure_positiveBlockProjector (Nat.succ_pos _)).mono
      fun _ h b ↦ (h.2 b).ne') E hE hPos

end NHBandPoisson
