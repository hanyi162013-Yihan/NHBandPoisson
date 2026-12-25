module

public import NHBandPoisson.PeriodicOrderedFullPowerMomentLaw

/-! The power-two readout and its limiting variance agree exactly
with the earlier participation readout and its Gaussian law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem sphericalPowerMoment_two_eq_normalizedBlockShareIPR (n : ℕ) (u : Fin (n + 1) → ℝ) :
    sphericalPowerMoment 2 u = normalizedBlockShareIPR u := by
  rw [sphericalPowerMoment_eq_scaled_sum]
  unfold normalizedBlockShareIPR
  have hW : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem sphericalPowerMomentMean_two (n : ℕ) :
    sphericalPowerMomentMean n 2 = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  unfold sphericalPowerMomentMean sphericalPowerMomentFactor
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast
  norm_num [Nat.factorial_succ]
  field_simp
  ring

theorem centeredSphericalPowerCoordinate_two_eq_participation (n : ℕ) (u : Fin (n + 1) → ℝ) :
    centeredSphericalPowerCoordinate n 2 u = centeredSphericalParticipation n u := by
  unfold centeredSphericalPowerCoordinate centeredSphericalParticipation
  rw [sphericalPowerMoment_two_eq_normalizedBlockShareIPR, sphericalPowerMomentMean_two]
  push_cast
  rfl

theorem centeredMarkedSitePowerMoment_two_eq_participation {L n : ℕ} [NeZero L]
    (P : BandMatrix (n + 1) L) (hMass : ∀ b, 0 < markedBlockMass P b) :
    centeredMarkedSitePowerMoment 2 n P = centeredMarkedSiteParticipation n P := by
  let m := markedBlockMass P
  have hSum : (∑ b, m b ^ 2) ≠ 0 := ((sq_pos_of_pos (hMass 0)).trans_le
    (Finset.single_le_sum (f := fun b ↦ m b ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))).ne'
  rw [centeredMarkedSiteParticipation_eq_readShares n P (fun b ↦ (hMass b).ne'),
    centeredSiteToBlockParticipation_eq_weightedProductSum n _ hSum]
  change (∑ b, unitBlockPowerWeights 2 m b * centeredSphericalPowerCoordinate n 2 (eigenlineCoordinateShares P b)) =
    ∑ b, unitSquaredMassWeights m b * centeredSphericalParticipation n (eigenlineCoordinateShares P b)
  simp only [centeredSphericalPowerCoordinate_two_eq_participation, unitBlockPowerWeights, unitSquaredMassWeights,
    ← pow_mul, show (2 : ℕ) * 2 = 4 by decide]

theorem sitePowerMomentGaussianLaw_two_eq_participation :
    sitePowerMomentGaussianLaw 2 = participationGaussianLaw := by
  have h : sphericalPowerMomentVariance 2 = 4 := by
    norm_num [sphericalPowerMomentVariance, sphericalPowerMomentCovariance, Nat.factorial_succ]
  apply ProbabilityMeasure.toMeasure_injective
  change gaussianReal 0 (sphericalPowerMomentVariance 2).toNNReal = gaussianReal 0 4
  rw [h]
  norm_num

end NHBandPoisson
