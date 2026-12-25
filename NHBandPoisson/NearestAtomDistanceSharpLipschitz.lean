module

public import NHBandPoisson.PoissonNearestSmallSeparationRate
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The right slope yields the best global Lipschitz constant by
subdividing a separation into equal small displacements. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem hasDerivWithinAt_nearestAtomDistanceProbability_zero :
    HasDerivWithinAt nearestAtomDistanceProbability (-(4/Real.pi)) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  apply tendsto_nearestAtomDistanceDisagreement_div_zero_pos.neg.congr
  intro r
  rw [slope_def_field, nearestAtomDistanceProbability_zero, sub_zero]
  change -(nearestAtomDistanceDisagreement r / r) = _
  rw [nearestAtomDistanceDisagreement, ← neg_div, neg_sub]

theorem nearestAtomDistanceDisagreement_le_four_div_pi_mul {r : ℝ} (hr : 0 ≤ r) :
    nearestAtomDistanceDisagreement r ≤ (4/Real.pi)*r := by
  rcases hr.eq_or_lt with hr₀ | hr
  · subst r
    simp [nearestAtomDistanceDisagreement, nearestAtomDistanceProbability_zero]
  let u (n : ℕ) := r/((n+1 : ℕ) : ℝ)
  have huPos (n : ℕ) : 0 < u n := div_pos hr (by positivity)
  have hu : Tendsto u atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1),
      Eventually.of_forall huPos⟩
  have hLim := (tendsto_nearestAtomDistanceDisagreement_div_zero_pos.comp hu).mul_const r
  apply ge_of_tendsto' hLim
  intro n
  have hn : (((n+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hEq : ((n+1 : ℕ) : ℝ)*u n = r := by unfold u; field_simp [hn]
  calc
    _ = nearestAtomDistanceDisagreement (((n+1 : ℕ) : ℝ)*u n) := by rw [hEq]
    _ ≤ ((n+1 : ℕ) : ℝ)*nearestAtomDistanceDisagreement (u n) :=
      nearestAtomDistanceDisagreement_nat_mul_le (huPos n).le (n+1)
    _ = _ := by
      change (((n+1 : ℕ) : ℝ))*nearestAtomDistanceDisagreement (u n) =
        (nearestAtomDistanceDisagreement (u n) / u n)*r
      unfold u
      field_simp [hn, hr.ne']

theorem abs_nearestAtomDistanceProbability_sub_le_sharp {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |nearestAtomDistanceProbability r - nearestAtomDistanceProbability s| ≤ (4/Real.pi)*|r-s| :=
  (abs_nearestAtomDistanceProbability_sub_le_disagreement hr hs).trans
    (nearestAtomDistanceDisagreement_le_four_div_pi_mul (abs_nonneg _))

theorem four_div_pi_le_of_nearestAtomDistance_lipschitz_bound {C : ℝ}
    (hC : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      |nearestAtomDistanceProbability r - nearestAtomDistanceProbability s| ≤ C*|r-s|) :
    4/Real.pi ≤ C := by
  apply le_of_tendsto tendsto_nearestAtomDistanceDisagreement_div_zero_pos
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  have hr₀ : 0 < r := hr
  apply (div_le_iff₀ hr₀).mpr
  have h := hC 0 r le_rfl hr₀.le
  rw [nearestAtomDistanceProbability_zero, zero_sub, abs_neg, abs_of_pos hr₀] at h
  exact (le_abs_self _).trans h

end NHBandPoisson.PlanarPoissonSample
