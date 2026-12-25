module

public import NHBandPoisson.SphericalEntropyParticipationExactCovariance
public import NHBandPoisson.EigenlineSiteEntropyPowerLimit

/-! The exact finite-width entropy and power covariances pass from
one block to a prescribed whole-eigenline mass profile. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NHBandPoisson

variable {I : Type*}

def sphericalEntropyPowerFiniteCovariance (p : I → ℕ) (n : ℕ) : Matrix (Option I) (Option I) ℝ :=
  fun i j ↦ ∫ u, centeredSphericalEntropyPowerCoordinate p n i u *
    centeredSphericalEntropyPowerCoordinate p n j u ∂sphericalCoordinateShareLaw (n + 1)

theorem covariance_centeredSphericalEntropyPowerCoordinate (p : I → ℕ) (n : ℕ) (i j : Option I) :
    cov[centeredSphericalEntropyPowerCoordinate p n i, centeredSphericalEntropyPowerCoordinate p n j;
      sphericalCoordinateShareLaw (n + 1)] = sphericalEntropyPowerFiniteCovariance p n i j := by
  rw [covariance_eq_sub (memLp_centeredSphericalEntropyPowerCoordinate_two p n i)
    (memLp_centeredSphericalEntropyPowerCoordinate_two p n j)]
  change sphericalEntropyPowerFiniteCovariance p n i j -
    (∫ u, centeredSphericalEntropyPowerCoordinate p n i u ∂sphericalCoordinateShareLaw (n + 1)) *
    (∫ u, centeredSphericalEntropyPowerCoordinate p n j u ∂sphericalCoordinateShareLaw (n + 1)) = _
  rw [integral_centeredSphericalEntropyPowerCoordinate, zero_mul, sub_zero]

theorem sphericalEntropyPowerFiniteCovariance_entropy (p : I → ℕ) (n : ℕ) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    sphericalEntropyPowerFiniteCovariance p n none none =
      w * (harmonicSecond (n + 1) - Real.pi ^ 2 / 6 + 2 * (Real.pi ^ 2 / 6 - 1) / (w + 1)) := by
  intro w
  simpa only [sphericalEntropyPowerFiniteCovariance, centeredSphericalEntropyPowerCoordinate, pow_two] using
    integral_centeredSphericalEntropyFluctuation_sq_exact n

theorem sphericalEntropyPowerFiniteCovariance_mixed (p : I → ℕ) (n : ℕ) (i : I) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    sphericalEntropyPowerFiniteCovariance p n none (some i) =
      ((p i).factorial : ℝ) * ((((p i + 1 : ℕ) : ℝ)) * (harmonic (p i) : ℝ) - (p i : ℝ) -
        (w + (p i : ℝ)) * ((harmonic (n + p i + 1) : ℝ) - (harmonic (n + 1) : ℝ))) /
        scaledGammaMoment n (p i + 1) :=
  integral_centeredSphericalEntropy_mul_power_exact n (p i)

theorem sphericalEntropyPowerFiniteCovariance_participation (p : I → ℕ) (n : ℕ) (i : I) (hi : p i = 2) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    sphericalEntropyPowerFiniteCovariance p n none (some i) =
      w ^ 2 * (w - 1) / ((w + 1) ^ 2 * (w + 2)) := by
  intro w
  change (∫ u, centeredSphericalEntropyFluctuation n u * centeredSphericalPowerCoordinate n (p i) u
    ∂sphericalCoordinateShareLaw (n + 1)) = _
  rw [hi]
  exact integral_centeredSphericalEntropy_mul_participation_exact n

def centeredSiteEntropyPowerFromShares {L : ℕ} (p : I → ℕ) (n : ℕ) (m : Fin L → ℝ)
    (u : Fin L → Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Option I) :=
  coordinateWeightedProductSum (fun i ↦ unitBlockPowerWeights (entropyPowerWeightOrder p i) m)
    (centeredSphericalEntropyPowerFluctuation p n) u

theorem markedSiteEntropyPowerVector_eq_fromShares {L : ℕ} (p : I → ℕ) (n : ℕ) (P : BandMatrix (n + 1) L) :
    markedSiteEntropyPowerVector p n P =
      centeredSiteEntropyPowerFromShares p n (markedBlockMass P) (eigenlineCoordinateShares P) := rfl

variable [Fintype I]

theorem covariance_centeredSiteEntropyPowerFromShares {L : ℕ}
    (p : I → ℕ) (n : ℕ) (m : Fin L → ℝ) (i j : Option I) :
    cov[fun u ↦ centeredSiteEntropyPowerFromShares p n m u i,
      fun u ↦ centeredSiteEntropyPowerFromShares p n m u j; blockCoordinateShareLaw (n + 1) L] =
      (sphericalEntropyPowerFiniteCovariance p n ⊙
        powerWeightGram (fun i ↦ unitBlockPowerWeights (entropyPowerWeightOrder p i) m)) i j := by
  have h := covariance_coordinateWeightedProductSum (sphericalCoordinateShareLaw (n + 1))
    (fun i ↦ unitBlockPowerWeights (entropyPowerWeightOrder p i) m)
    (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable
    (memLp_centeredSphericalEntropyPowerCoordinate_two p n) i j
  change _ = (∑ b, unitBlockPowerWeights (entropyPowerWeightOrder p i) m b *
    unitBlockPowerWeights (entropyPowerWeightOrder p j) m b) *
    cov[centeredSphericalEntropyPowerCoordinate p n i, centeredSphericalEntropyPowerCoordinate p n j;
      sphericalCoordinateShareLaw (n + 1)] at h
  rw [covariance_centeredSphericalEntropyPowerCoordinate] at h
  exact h.trans (mul_comm _ _)

end NHBandPoisson
