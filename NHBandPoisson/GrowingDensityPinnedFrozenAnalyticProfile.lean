module

public import NHBandPoisson.GrowingDensityPinnedFrozenAnalyticScore
public import NHBandPoisson.GrowingDensityFrozenPinScore

/-! The score obtained by freezing the actual marginal agrees with the
explicit score coefficient used by the disk expansion. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem growingDensityPinnedFrozenAnalyticScore_eq_frozenPinScore (q : ℝ) (j : ℤ) :
    growingDensityPinnedFrozenAnalyticScore q j=growingDensityFrozenPinScoreCoefficient j q := by
  unfold growingDensityPinnedFrozenAnalyticScore growingDensityFrozenPinScoreCoefficient
    growingDensityPinnedMassSlope
  rw [growingDensityPinnedAnalyticTerm_at_zero]
  by_cases hl : j=(-1)
  · subst j
    norm_num [div_mul_div_comm]
    congr 1
    rw [← neg_div]
    ring
  · by_cases hr : j=0
    · subst j
      norm_num [div_mul_div_comm]
    · simp [hl,hr,neg_div]

end NHBandPoisson
