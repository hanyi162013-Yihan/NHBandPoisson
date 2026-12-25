module

public import NHBandPoisson.ExponentialEntropyScore
public import NHBandPoisson.SphericalParticipationFluctuation

/-! Normalized exponential coordinates give the entropy fluctuation as
the linear score divided by the sample mean plus a quadratic error. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def sphericalEntropyDeficit {W : ℕ} (u : Fin W → ℝ) : ℝ :=
  (∑ j, ((W : ℝ) * u j) * Real.log ((W : ℝ) * u j)) / W

theorem continuous_sphericalEntropyDeficit (W : ℕ) :
    Continuous (sphericalEntropyDeficit (W := W)) :=
  (continuous_finsetSum _ fun j _ ↦
    Real.continuous_mul_log.comp (continuous_const.mul (continuous_apply j))).div_const (W : ℝ)

theorem sphericalEntropyDeficit_eq_log_sub_entropy {W : ℕ} (hW : 0 < W) (u : Fin W → ℝ)
    (hSum : ∑ j, u j = 1) :
    sphericalEntropyDeficit u = Real.log W - ∑ j, Real.negMulLog (u j) := by
  have hw : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hTerm j : ((W : ℝ) * u j) * Real.log ((W : ℝ) * u j) =
      (W : ℝ) * ((u j) * Real.log W + (u j) * Real.log (u j)) := by
    by_cases h : u j = 0
    · simp [h]
    · rw [Real.log_mul hw h]
      ring
  unfold sphericalEntropyDeficit
  simp only [hTerm, ← Finset.mul_sum, mul_div_cancel_left₀ _ hw, Finset.sum_add_distrib,
    ← Finset.sum_mul, hSum, one_mul, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]

def exponentialMulLogAverage {W : ℕ} (x : Fin W → ℝ) : ℝ :=
  (∑ j, x j * Real.log (x j)) / W

theorem sphericalEntropyDeficit_normalizeCoordinateWeights {W : ℕ} (hW : 0 < W)
    (x : Fin W → ℝ) (hA : 0 < powerAverage 1 x) :
    sphericalEntropyDeficit (normalizeCoordinateWeights x) =
      exponentialMulLogAverage x / powerAverage 1 x - Real.log (powerAverage 1 x) := by
  let a := powerAverage 1 x
  let S := ∑ j, x j
  have hw : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have ha : a = S / W := by simp [a, S, powerAverage]
  change 0 < a at hA
  have hS : S ≠ 0 := by
    intro h
    rw [ha, h, zero_div] at hA
    exact (lt_irrefl 0) hA
  have hJ j : (W : ℝ) * normalizeCoordinateWeights x j = x j / a := by
    change (W : ℝ) * (x j / S) = x j / a
    rw [ha]
    field_simp
  have hT j : (x j / a) * Real.log (x j / a) =
      (x j * Real.log (x j) - x j * Real.log a) / a := by
    by_cases h : x j = 0
    · simp [h]
    · rw [Real.log_div h hA.ne']
      ring
  unfold sphericalEntropyDeficit
  simp_rw [hJ, hT, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change ((∑ j, x j * Real.log (x j)) - S * Real.log a) / a / W =
    ((∑ j, x j * Real.log (x j)) / W) / a - Real.log a
  have hSum : S = a * W := (eq_div_iff hw).mp ha |>.symm
  rw [hSum]
  field_simp [hA.ne', hw]

theorem unitExpScoreLinearFluctuation_entropy_eq {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ) :
    unitExpScoreLinearFluctuation exponentialEntropyScore W x =
      Real.sqrt W * (exponentialMulLogAverage x - sphericalEntropyDeficitLimit -
        (sphericalEntropyDeficitLimit + 1) * (powerAverage 1 x - 1)) := by
  have hw : (0 : ℝ) < W := by exact_mod_cast hW
  have hr : Real.sqrt (W : ℝ) ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  have hScale : (Real.sqrt (W : ℝ))⁻¹ = Real.sqrt W / (W : ℝ) := by
    apply (eq_div_iff hw.ne').mpr
    calc
      _ = (Real.sqrt (W : ℝ))⁻¹ * (Real.sqrt (W : ℝ)) ^ 2 :=
        congrArg ((Real.sqrt (W : ℝ))⁻¹ * ·) (Real.sq_sqrt hw.le).symm
      _ = _ := by field_simp
  unfold unitExpScoreLinearFluctuation exponentialEntropyScore exponentialMulLogAverage powerAverage
  simp only [pow_one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [hScale]
  field_simp

def entropyNormalizationRemainder (a : ℝ) : ℝ :=
  (a - 1) / a - Real.log a

theorem abs_entropyNormalizationRemainder_le {a : ℝ} (ha : 0 < a) :
    |entropyNormalizationRemainder a| ≤ (a - 1) ^ 2 / a := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at h
  have hLower : (a - 1) / a ≤ Real.log a := by
    rw [sub_div, div_self ha.ne', one_div]
    linarith
  unfold entropyNormalizationRemainder
  rw [abs_of_nonpos (sub_nonpos.mpr hLower)]
  calc
    _ ≤ (a - 1) - (a - 1) / a := by linarith [Real.log_le_sub_one_of_pos ha]
    _ = _ := by field_simp

def sphericalEntropyFluctuation (W : ℕ) (u : Fin W → ℝ) : ℝ :=
  Real.sqrt W * (sphericalEntropyDeficit u - sphericalEntropyDeficitLimit)

theorem continuous_sphericalEntropyFluctuation (W : ℕ) :
    Continuous (sphericalEntropyFluctuation W) :=
  ((continuous_sphericalEntropyDeficit W).sub continuous_const).const_mul _

theorem sphericalEntropyFluctuation_of_exponential {W : ℕ} (hW : 0 < W)
    (x : Fin W → ℝ) (hA : 0 < powerAverage 1 x) :
    sphericalEntropyFluctuation W (normalizeCoordinateWeights x) =
      unitExpScoreLinearFluctuation exponentialEntropyScore W x / powerAverage 1 x +
        Real.sqrt W * entropyNormalizationRemainder (powerAverage 1 x) := by
  unfold sphericalEntropyFluctuation entropyNormalizationRemainder
  rw [sphericalEntropyDeficit_normalizeCoordinateWeights hW x hA,
    unitExpScoreLinearFluctuation_entropy_eq hW x]
  field_simp
  ring

end NHBandPoisson
