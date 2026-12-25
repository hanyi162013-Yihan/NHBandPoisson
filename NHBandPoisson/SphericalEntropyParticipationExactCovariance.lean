module

public import NHBandPoisson.SphericalEntropyPowerExactCovariance

/-! At order two the mixed entropy covariance simplifies to a rational
function of the positive spherical width. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem integral_centeredSphericalEntropy_mul_participation_exact (n : ℕ) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    (∫ u, centeredSphericalEntropyFluctuation n u * centeredSphericalPowerCoordinate n 2 u
      ∂sphericalCoordinateShareLaw (n + 1)) = w ^ 2 * (w - 1) / ((w + 1) ^ 2 * (w + 2)) := by
  intro w
  have hw : 0 < w := by dsimp [w]; positivity
  have hw₁ : w + 1 ≠ 0 := by linarith
  have hw₂ : w + 2 ≠ 0 := by linarith
  have hM : scaledGammaMoment n (2 + 1) = ((w + 1) / w) * ((w + 2) / w) := by
    rw [scaledGammaMoment_succ n 2, scaledGammaMoment_succ n 1, scaledGammaMoment_one, one_mul]
    change (w + ((1 : ℕ) : ℝ)) / w * (w + ((2 : ℕ) : ℝ)) / w = _
    norm_num only [Nat.cast_one, Nat.cast_ofNat]
    ring
  have hH : (harmonic (n + 2 + 1) : ℝ) - (harmonic (n + 1) : ℝ) =
      (w + 1)⁻¹ + (w + 2)⁻¹ := by
    rw [show n + 2 + 1 = ((n + 1) + 1) + 1 by omega, harmonic_succ ((n + 1) + 1), harmonic_succ (n + 1)]
    norm_num [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, w]
    ring_nf
  rw [integral_centeredSphericalEntropy_mul_power_exact n 2, hM, hH]
  norm_num [harmonic_succ, harmonic_zero, Nat.factorial_succ]
  have he : (n : ℝ) + 1 = w := by dsimp [w]; norm_num
  rw [he]
  change 2 * (5 / 2 - (w + 2) * ((w + 1)⁻¹ + (w + 2)⁻¹)) /
    ((w + 1) / w * ((w + 2) / w)) = _
  field_simp [hw.ne', hw₁, hw₂]
  ring

end NHBandPoisson
