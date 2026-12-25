module

public import NHBandPoisson.EigenlineSiteWeightedBlockLimit
public import NHBandPoisson.SphericalEntropyPowerMeanSquareCoupling
public import NHBandPoisson.SiteEntropyDeficit

/-! Joint entropy and power fluctuations of sampled ring and open-chain
eigenlines. The mixed covariance retains the full block-mass overlaps. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix

namespace NHBandPoisson

universe u v

variable {I : Type u}

def entropyPowerWeightOrder (p : I → ℕ) : Option I → ℕ
  | none => 1
  | some i => p i

def markedSiteEntropyPowerVector {L : ℕ} (p : I → ℕ) (n : ℕ) (P : BandMatrix (n + 1) L) :
    EuclideanSpace ℝ (Option I) :=
  markedSiteWeightedBlockReadout (entropyPowerWeightOrder p) (centeredSphericalEntropyPowerFluctuation p n) P

theorem markedSiteEntropyPowerVector_none {L : ℕ} (p : I → ℕ) (n : ℕ) (P : BandMatrix (n + 1) L) :
    markedSiteEntropyPowerVector p n P none = centeredMarkedSiteEntropyFluctuation n P := rfl

theorem markedSiteEntropyPowerVector_some {L : ℕ} (p : I → ℕ) (n : ℕ) (P : BandMatrix (n + 1) L)
    (i : I) : markedSiteEntropyPowerVector p n P (some i) = markedSitePowerMomentVector p n P i := rfl

variable [Fintype I]

theorem measurable_markedSiteEntropyPowerVector {L : ℕ} (p : I → ℕ) (n : ℕ) :
    Measurable (markedSiteEntropyPowerVector (L := L) p n) :=
  measurable_markedSiteWeightedBlockReadout _
    (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable

variable [DecidableEq I]

def sphericalEntropyPowerCovarianceCone (p : I → ℕ) : GaussianCovarianceCone (Option I) :=
  ⟨sphericalEntropyPowerCovariance p, posSemidef_sphericalEntropyPowerCovariance p⟩

def siteEntropyPowerProjectorCovariance {L : ℕ} (p : I → ℕ) (m : Fin L → ℝ) :
    GaussianCovarianceCone (Option I) :=
  eigenlineWeightedBlockCovariance (entropyPowerWeightOrder p) (sphericalEntropyPowerCovarianceCone p) m

theorem measurable_siteEntropyPowerProjectorCovariance {L : ℕ} (p : I → ℕ) :
    Measurable (siteEntropyPowerProjectorCovariance (L := L) p) :=
  measurable_eigenlineWeightedBlockCovariance _ _

theorem siteEntropyPowerProjectorCovariance_mixed {L : ℕ} (p : I → ℕ) (m : Fin L → ℝ) (i : I) :
    (siteEntropyPowerProjectorCovariance p m).val none (some i) =
      entropyPowerScoreCovariance (p i) * ∑ b, unitBlockPowerWeights 1 m b * unitBlockPowerWeights (p i) m b := rfl

theorem siteEntropyPowerProjectorCovariance_participation {L : ℕ} (p : I → ℕ)
    (m : Fin L → ℝ) (i : I) (hi : p i = 2) :
    (siteEntropyPowerProjectorCovariance p m).val none (some i) =
      (∑ b, m b ^ 3) / (Real.sqrt (∑ b, m b ^ 2) * Real.sqrt (∑ b, m b ^ 4)) := by
  rw [siteEntropyPowerProjectorCovariance_mixed, hi, entropyPowerScoreCovariance_two, one_mul]
  simp only [unitBlockPowerWeights, pow_one, ← pow_mul]
  simp_rw [div_mul_div_comm, ← pow_succ']
  rw [← Finset.sum_div]

def EigenlineSiteEntropyPowerJointLimit (p : I → ℕ) (N L : ℕ → ℕ)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n))) : Prop :=
  EigenlineSiteWeightedBlockJointLimit.{u, v} (entropyPowerWeightOrder p) (sphericalEntropyPowerCovarianceCone p)
    (fun n ↦ (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable) N L M

theorem eigenlineSiteEntropyPowerJointLimit_of_shareLaw (p : I → ℕ) (N L : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    (hShare : ∀ n, (M n : Measure (EigenpairMark (N n + 1) (L n))).map
      (fun a ↦ (spectralAndBlockMasses a, eigenlineCoordinateShares a.2)) =
      ((M n : Measure (EigenpairMark (N n + 1) (L n))).map spectralAndBlockMasses).prod
        (blockCoordinateShareLaw (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ a ∂(M n : Measure (EigenpairMark (N n + 1) (L n))), ∀ b, markedBlockMass a.2 b ≠ 0) :
    EigenlineSiteEntropyPowerJointLimit p N L M := by
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := exists_centeredSphericalEntropyPower_meanSquareCoupling p
  exact eigenlineSiteWeightedBlockJointLimit_of_shareLaw (entropyPowerWeightOrder p)
    (sphericalEntropyPowerCovarianceCone p)
    (fun n ↦ (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable)
    (memLp_centeredSphericalEntropyPowerFluctuationLaw_coordinate p)
    (integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate p)
    C hC₁ hC₂ hMoment N L hN hL M hShare hMass

theorem eigenlineSiteEntropyPowerJointLimit_conditioned_of_shareLaw (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (μ : ∀ n, Measure (EigenpairMark (N n + 1) (L n))) [∀ n, IsFiniteMeasure (μ n)]
    (hShare : ∀ n, (μ n).map (fun a ↦ (spectralAndBlockMasses a, eigenlineCoordinateShares a.2)) =
      ((μ n).map spectralAndBlockMasses).prod (blockCoordinateShareLaw (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ a ∂μ n, ∀ b, markedBlockMass a.2 b ≠ 0)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, μ n (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    EigenlineSiteEntropyPowerJointLimit p N L
      (fun n ↦ conditionedEigenpairGeometryLaw (μ n) (E n) (hPos n)) :=
  eigenlineSiteEntropyPowerJointLimit_of_shareLaw p N L hN hL _
    (fun n ↦ map_conditionedEigenpairGeometryLaw_blockCoordinateShares (μ n) (hShare n) (hE n) (hPos n))
    (fun n ↦ cond_absolutelyContinuous.ae_le (hMass n))

theorem eigenlineSiteEntropyPowerJointLimit_ringConditioned (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 4 ≤ L n)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, rightEigenpairIntensity (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsProbabilityMeasure (rightEigenpairIntensity (N n + 1) (L n)) :=
      fun n ↦ isProbabilityMeasure_rightEigenpairIntensity (Nat.succ_pos _) (by have := hL n; omega)
    EigenlineSiteEntropyPowerJointLimit p N L
      (fun n ↦ conditionedEigenpairGeometryLaw (rightEigenpairIntensity (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  exact eigenlineSiteEntropyPowerJointLimit_conditioned_of_shareLaw p N L hN (fun n ↦ by have := hL n; omega) _
    (fun n ↦ map_rightEigenpairIntensity_blockCoordinateShares (Nat.succ_pos _) (hL n))
    (fun n ↦ (ae_rightEigenpairIntensity_positiveBlockProjector (Nat.succ_pos _) (hL n)).mono
      fun _ h b ↦ (h.2 b).ne') E hE hPos

theorem eigenlineSiteEntropyPowerJointLimit_openConditioned (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hPos : ∀ n, openRightEigenpairCountingMeasure (N n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0) :
    let : ∀ n, IsFiniteMeasure (openRightEigenpairCountingMeasure (N n + 1) (L n)) := fun n ↦ by
      unfold openRightEigenpairCountingMeasure
      infer_instance
    EigenlineSiteEntropyPowerJointLimit p N L
      (fun n ↦ conditionedEigenpairGeometryLaw (openRightEigenpairCountingMeasure (N n + 1) (L n)) (E n) (hPos n)) := by
  intro _
  exact eigenlineSiteEntropyPowerJointLimit_conditioned_of_shareLaw p N L hN hL _
    (fun _ ↦ map_openRightEigenpairCountingMeasure_blockCoordinateShares (Nat.succ_pos _))
    (fun _ ↦ (ae_openRightEigenpairCountingMeasure_positiveBlockProjector (Nat.succ_pos _)).mono
      fun _ h b ↦ (h.2 b).ne') E hE hPos

end NHBandPoisson
