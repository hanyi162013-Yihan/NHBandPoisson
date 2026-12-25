module

public import NHBandPoisson.RandomProfilePowerMomentLimit
public import NHBandPoisson.SitePowerMomentLimit
public import NHBandPoisson.ConditionedEigenlineParticipationJointCLT

/-! The joint limit with profile-dependent Gaussian covariance is
a limit for actual sampled ring and open-chain eigenline power sums. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {L : ℕ}

theorem measurable_unitBlockPowerWeights (k : ℕ) :
    Measurable (unitBlockPowerWeights (L := L) k) := by
  apply Measurable.of_eval
  intro b
  exact ((measurable_pi_apply b).pow_const k).div (Real.continuous_sqrt.measurable.comp
    (Finset.measurable_fun_sum _ fun j _ ↦ ((measurable_pi_apply j).pow_const k).pow_const 2))

def markedSitePowerMomentVector (p : I → ℕ) (n : ℕ) (P : BandMatrix (n + 1) L) : EuclideanSpace ℝ I :=
  centeredSitePowerMomentVector p n (markedBlockMass P) (eigenlineCoordinateShares P)

omit [DecidableEq I] in
theorem measurable_markedSitePowerMomentVector (p : I → ℕ) (n : ℕ) :
    Measurable (markedSitePowerMomentVector (L := L) p n) := by
  unfold markedSitePowerMomentVector centeredSitePowerMomentVector coordinateWeightedProductSum
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_fun_sum
  intro b _
  have hMass : Measurable (markedBlockMass (W := n + 1) (ℓ := L)) :=
    Measurable.of_eval fun j ↦ (continuous_markedBlockMass j).measurable
  have hWeight : Measurable (fun P : BandMatrix (n + 1) L ↦ unitBlockPowerWeights (p i) (markedBlockMass P) b) :=
    (measurable_pi_apply b).comp ((measurable_unitBlockPowerWeights (p i)).comp hMass)
  have hShares : Measurable (fun P : BandMatrix (n + 1) L ↦ eigenlineCoordinateShares P b) :=
    (measurable_pi_apply b).comp measurable_eigenlineCoordinateShares
  exact hWeight.mul ((continuous_centeredSphericalPowerCoordinate n (p i)).measurable.comp hShares)

theorem sitePowerMomentFromShares_lineProjector (n k : ℕ) {v : BandVector (n + 1) L}
    (hv : ∀ b, blockMass v b ≠ 0) :
    sitePowerMomentFromShares k (markedBlockMass (lineProjector v)) (eigenlineCoordinateShares (lineProjector v)) =
      ((((n + 1 : ℕ) : ℝ) ^ k) / ((n + 1 : ℕ) : ℝ)) *
        ((∑ b : Fin L, ∑ j : Fin (n + 1), ‖v (b, j)‖ ^ (2 * k)) / ∑ b, (blockMass v b) ^ k) := by
  rw [sitePowerMomentFromShares_eq_site_sum n k]
  have hShare (b : Fin L) (j : Fin (n + 1)) :
      markedBlockMass (lineProjector v) b * eigenlineCoordinateShares (lineProjector v) b j = ‖v (b, j)‖ ^ 2 := by
    rw [eigenlineCoordinateShares, lineProjector_apply_diag, markedBlockMass_lineProjector]
    exact mul_div_cancel₀ _ (hv b)
  have hNum : (∑ b : Fin L, ∑ j : Fin (n + 1),
      (markedBlockMass (lineProjector v) b * eigenlineCoordinateShares (lineProjector v) b j) ^ k) =
      ∑ b : Fin L, ∑ j : Fin (n + 1), (‖v (b, j)‖ ^ 2) ^ k :=
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℝ ↦ x ^ k) (hShare b j)
  rw [hNum]
  simp only [markedBlockMass_lineProjector, pow_mul]

def sitePowerMomentProjectorCovariance (p : I → ℕ) (a : Fin L → ℝ) :
    GaussianCovarianceCone I :=
  profilePowerMomentCovariance p (fun i ↦ unitBlockPowerWeights (p i) a)

theorem measurable_sitePowerMomentProjectorCovariance (p : I → ℕ) :
    Measurable (sitePowerMomentProjectorCovariance (L := L) p) :=
  measurable_profilePowerMomentCovariance p (Measurable.of_eval fun i ↦ measurable_unitBlockPowerWeights (p i))

def EigenlineSitePowerMomentJointLimit (p : I → ℕ) (N L : ℕ → ℕ)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n))) : Prop :=
  ∀ {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X],
    ∀ {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
      {Q : ProbabilityMeasure (X × GaussianCovarianceCone I)},
      Tendsto (fun n ↦ (M n).map (fun e ↦ (R n (spectralAndBlockMasses e),
        sitePowerMomentProjectorCovariance p (markedBlockMass e.2)))) atTop (𝓝 Q) →
      Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_markedSitePowerMomentVector p (N n)).comp measurable_snd)))
        atTop (𝓝 (gaussianCovarianceMarkedLaw Q))

set_option maxHeartbeats 1900000 in
theorem eigenlineSitePowerMomentJointLimit_of_shareLaw (p : I → ℕ) (N L : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    (hShare : ∀ n, (M n : Measure (EigenpairMark (N n + 1) (L n))).map
      (fun e ↦ (spectralAndBlockMasses e, eigenlineCoordinateShares e.2)) =
      ((M n : Measure (EigenpairMark (N n + 1) (L n))).map spectralAndBlockMasses).prod
        (blockCoordinateShareLaw (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ e ∂(M n : Measure (EigenpairMark (N n + 1) (L n))), ∀ b, markedBlockMass e.2 b ≠ 0) :
    EigenlineSitePowerMomentJointLimit p N L M := by
  intro X _ _ _ _ R hR Q hWeak
  let P n := (M n).map spectralAndBlockMasses
  let A n := ℂ × (Fin (L n) → ℝ)
  let w n (a : A n) (i : I) := unitBlockPowerWeights (p i) a.2
  have hw n : Measurable (w n) := Measurable.of_eval fun i ↦
    (measurable_unitBlockPowerWeights (p i)).comp measurable_snd
  have hNorm n : ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1 := by
    let b : Fin (L n) := ⟨0, hL n⟩
    have hB : Measurable (fun a : A n ↦ a.2 b) := (measurable_pi_apply b).comp measurable_snd
    have hNonzero : ∀ᵐ a ∂(P n : Measure (A n)), a.2 b ≠ 0 := by
      apply (ae_map_iff measurable_spectralAndBlockMasses.aemeasurable (hB (measurableSet_singleton 0)).compl).mpr
      exact (hMass n).mono fun e he ↦ he b
    exact hNonzero.mono fun a ha i ↦ sum_unitBlockPowerWeights_sq (p i) a.2 ha
  have hWeak' : Tendsto (fun n ↦ (P n).map (fun a ↦ (R n a, profilePowerMomentCovariance p (w n a))))
      atTop (𝓝 Q) := by
    apply hWeak.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map ((hR n).prodMk (measurable_profilePowerMomentCovariance p (hw n)))
      measurable_spectralAndBlockMasses).symm
  have h := tendsto_weightedSphericalPowerMomentJointLaw_of_covariance p N L hN P hR hw hNorm hWeak'
  apply h.congr
  intro n
  let U := Fin (L n) → Fin (N n + 1) → ℝ
  let J (e : EigenpairMark (N n + 1) (L n)) := (spectralAndBlockMasses e, eigenlineCoordinateShares e.2)
  let F : A n × U → X × EuclideanSpace ℝ I :=
    coordinateWeightedProfileReadout (R n) (w n) (centeredSphericalPowerMomentFluctuation p (N n))
  have hJ : Measurable J :=
    measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hF : Measurable F := measurable_coordinateWeightedProfileReadout (hR n) (hw n)
    (continuous_centeredSphericalPowerMomentFluctuation p (N n)).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change (((M n : Measure (EigenpairMark (N n + 1) (L n))).map spectralAndBlockMasses).prod
      (blockCoordinateShareLaw (N n + 1) (L n))).map F =
    (M n : Measure (EigenpairMark (N n + 1) (L n))).map (F ∘ J)
  rw [← hShare n, Measure.map_map hF hJ]

theorem eigenlineSitePowerMomentJointLimit_conditioned_of_shareLaw (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (μ : ∀ n, Measure (EigenpairMark (N n + 1) (L n))) [∀ n, IsFiniteMeasure (μ n)]
    (hShare : ∀ n, (μ n).map (fun e ↦ (spectralAndBlockMasses e, eigenlineCoordinateShares e.2)) =
      ((μ n).map spectralAndBlockMasses).prod (blockCoordinateShareLaw (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ e ∂μ n, ∀ b, markedBlockMass e.2 b ≠ 0)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, μ n (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    EigenlineSitePowerMomentJointLimit p N L (fun n ↦ conditionedEigenpairGeometryLaw (μ n) (E n) (hPos n)) :=
  eigenlineSitePowerMomentJointLimit_of_shareLaw p N L hN hL _
    (fun n ↦ map_conditionedEigenpairGeometryLaw_blockCoordinateShares (μ n) (hShare n) (hE n) (hPos n))
    (fun n ↦ cond_absolutelyContinuous.ae_le (hMass n))

theorem eigenlineSitePowerMomentJointLimit_ringConditioned (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 4 ≤ L n)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, rightEigenpairIntensity (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsProbabilityMeasure (rightEigenpairIntensity (N n + 1) (L n)) :=
      fun n ↦ isProbabilityMeasure_rightEigenpairIntensity (Nat.succ_pos _) (by have := hL n; omega)
    EigenlineSitePowerMomentJointLimit p N L
      (fun n ↦ conditionedEigenpairGeometryLaw (rightEigenpairIntensity (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  exact eigenlineSitePowerMomentJointLimit_conditioned_of_shareLaw p N L hN (fun n ↦ by have := hL n; omega) _
    (fun n ↦ map_rightEigenpairIntensity_blockCoordinateShares (Nat.succ_pos _) (hL n))
    (fun n ↦ (ae_rightEigenpairIntensity_positiveBlockProjector (Nat.succ_pos _) (hL n)).mono
      fun _ h b ↦ (h.2 b).ne') E hE hPos

theorem eigenlineSitePowerMomentJointLimit_openConditioned (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, openRightEigenpairCountingMeasure (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsFiniteMeasure (openRightEigenpairCountingMeasure (N n + 1) (L n)) := fun n ↦ by
      unfold openRightEigenpairCountingMeasure
      infer_instance
    EigenlineSitePowerMomentJointLimit p N L
      (fun n ↦ conditionedEigenpairGeometryLaw (openRightEigenpairCountingMeasure (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  exact eigenlineSitePowerMomentJointLimit_conditioned_of_shareLaw p N L hN hL _
    (fun _ ↦ map_openRightEigenpairCountingMeasure_blockCoordinateShares (Nat.succ_pos _))
    (fun _ ↦ (ae_openRightEigenpairCountingMeasure_positiveBlockProjector (Nat.succ_pos _)).mono
      fun _ h b ↦ (h.2 b).ne') E hE hPos

end NHBandPoisson
