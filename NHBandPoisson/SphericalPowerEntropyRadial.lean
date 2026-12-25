module

public import NHBandPoisson.CenteredSphericalPowerMoments
public import NHBandPoisson.EntropyRadialResidual

/-! Exact finite-width centering isolates a radial residual in each
exponential score. The spherical direction is independent of the radius. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem unitExpEntropyScore_eq_centered_radial (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hA : 0 < powerAverage 1 x) :
    unitExpScoreLinearFluctuation exponentialEntropyScore (n + 1) x =
      centeredSphericalEntropyFluctuation n (normalizeCoordinateWeights x) * powerAverage 1 x +
        entropyRadialResidual n (powerAverage 1 x) := by
  let w : ℝ := ((n + 1 : ℕ) : ℝ)
  let A := powerAverage 1 x
  let F := unitExpScoreLinearFluctuation exponentialEntropyScore (n + 1) x
  let d := sphericalEntropyDeficit (normalizeCoordinateWeights x)
  have h := sphericalEntropyFluctuation_of_exponential (Nat.succ_pos n) x hA
  change Real.sqrt w * (d - sphericalEntropyDeficitLimit) =
    F / A + Real.sqrt w * ((A - 1) / A - Real.log A) at h
  change F = Real.sqrt w * (d - sphericalEntropyDeficitMean n) * A +
    Real.sqrt w * (A * Real.log A - A + 1 + A * (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit))
  have hA' : A ≠ 0 := hA.ne'
  field_simp [hA'] at h
  linear_combination -h

def powerRadialResidual (n k : ℕ) (a : ℝ) : ℝ :=
  Real.sqrt (((n + 1 : ℕ) : ℝ)) *
    (sphericalPowerMomentMean n k * a ^ k - (k.factorial : ℝ) -
      (k : ℝ) * (k.factorial : ℝ) * (a - 1))

theorem continuous_powerRadialResidual (n k : ℕ) : Continuous (powerRadialResidual n k) :=
  ((((continuous_id.pow k).const_mul _).sub continuous_const).sub ((continuous_id.sub continuous_const).const_mul _)).const_mul _

theorem memLp_scaledGammaMassLaw_pow_two (n k : ℕ) :
    MemLp (fun a : ℝ ↦ a ^ k) 2 (scaledGammaMassLaw n) := by
  apply (memLp_two_iff_integrable_sq (measurable_id.pow_const k).aestronglyMeasurable).mpr
  simp_rw [← pow_mul]
  exact integrable_scaledGammaMassLaw_pow n (k * 2)

theorem memLp_powerRadialResidual_two (n k : ℕ) : MemLp (powerRadialResidual n k) 2 (scaledGammaMassLaw n) := by
  have hA : MemLp (fun a : ℝ ↦ a - 1) 2 (scaledGammaMassLaw n) := by
    have hId : MemLp (fun a : ℝ ↦ a) 2 (scaledGammaMassLaw n) := by
      simpa only [pow_one] using memLp_scaledGammaMassLaw_pow_two n 1
    change MemLp ((fun a : ℝ ↦ a) - fun _ ↦ (1 : ℝ)) 2 (scaledGammaMassLaw n)
    exact hId.sub (memLp_const _)
  exact ((((memLp_scaledGammaMassLaw_pow_two n k).const_mul _).sub (memLp_const _)).sub (hA.const_mul _)).const_mul _

theorem unitExpPowerScore_eq_centered_radial (n k : ℕ) (x : Fin (n + 1) → ℝ) (hA : 0 < powerAverage 1 x) :
    unitExpScoreLinearFluctuation (exponentialPowerScore k) (n + 1) x =
      centeredSphericalPowerCoordinate n k (normalizeCoordinateWeights x) * (powerAverage 1 x) ^ k +
        powerRadialResidual n k (powerAverage 1 x) := by
  let w : ℝ := ((n + 1 : ℕ) : ℝ)
  let A := powerAverage 1 x
  let M := sphericalPowerMoment k (normalizeCoordinateWeights x)
  have hAvg : powerAverage k x = M * A ^ k := by
    have h := sphericalPowerMoment_of_normalize (Nat.succ_pos n) k x hA
    exact ((eq_div_iff (pow_ne_zero _ hA.ne')).mp h).symm
  have hLin := exponentialPowerLinearFluctuation_apply (Nat.succ_pos n) (fun _ : Unit ↦ k) x ()
  change unitExpScoreLinearFluctuation (exponentialPowerScore k) (n + 1) x =
    Real.sqrt w * (powerAverage k x - (k.factorial : ℝ) - (k : ℝ) * (k.factorial : ℝ) * (A - 1)) at hLin
  rw [hLin, hAvg]
  change Real.sqrt w * (M * A ^ k - (k.factorial : ℝ) - (k : ℝ) * (k.factorial : ℝ) * (A - 1)) =
    Real.sqrt w * (M - sphericalPowerMomentMean n k) * A ^ k + Real.sqrt w *
      (sphericalPowerMomentMean n k * A ^ k - (k.factorial : ℝ) - (k : ℝ) * (k.factorial : ℝ) * (A - 1))
  ring

theorem integral_unitExpSample_share_mul_radial (n : ℕ)
    {f : (Fin (n + 1) → ℝ) → ℝ} {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫ x, f (normalizeCoordinateWeights x) * g (powerAverage 1 x) ∂unitExpSample (n + 1)) =
      (∫ u, f u ∂sphericalCoordinateShareLaw (n + 1)) * ∫ a, g a ∂scaledGammaMassLaw n := by
  have hU := measurable_normalizeCoordinateWeights (n + 1)
  have hA := measurable_powerAverage (n + 1) 1
  have h := ((indepFun_unitExpSample_normalize_and_mean n).comp hf hg).integral_fun_mul_eq_mul_integral
    (hf.comp hU).aestronglyMeasurable (hg.comp hA).aestronglyMeasurable
  rw [sphericalCoordinateShareLaw_eq_map_unitExpSample, ← map_unitExpSample_mean]
  rw [integral_map hU.aemeasurable hf.aestronglyMeasurable, integral_map hA.aemeasurable hg.aestronglyMeasurable]
  exact h

end NHBandPoisson
