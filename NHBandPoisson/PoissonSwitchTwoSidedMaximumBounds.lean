module

public import NHBandPoisson.PoissonSwitchBrownianSignSymmetry
public import NHBandPoisson.PoissonSwitchBridgeUpperMaximum
public import NHBandPoisson.PoissonRawSwitchBridgeMaximum

/-! The exact one-sided tails give two-sided bounds for the
absolute maximum laws of the Brownian switch path and bridge. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem pathAbove_union_neg_preimage_eq_norm_tail {a : ℝ} (ha : 0 ≤ a) :
    pathAbove a ∪ (fun f : C(unitInterval, ℝ) ↦ -f) ⁻¹' pathAbove a =
      {f : C(unitInterval, ℝ) | a < ‖f‖} := by
  ext f
  have hNorm : a < ‖f‖ ↔ ∃ t : unitInterval, a < |f t| := by
    rw [← not_le, f.norm_le ha]
    simp only [Real.norm_eq_abs,not_forall,not_le]
  change ((∃ t : unitInterval, a < f t) ∨ (∃ t : unitInterval, a < (-f) t)) ↔ a < ‖f‖
  rw [hNorm]
  simp only [ContinuousMap.neg_apply]
  constructor
  · rintro (⟨t,ht⟩ | ⟨t,ht⟩)
    · exact ⟨t,ht.trans_le (le_abs_self _)⟩
    · exact ⟨t,ht.trans_le (neg_le_abs _)⟩
  · rintro ⟨t,ht⟩
    rcases le_total 0 (f t) with h | h
    · exact Or.inl ⟨t,by rwa [abs_of_nonneg h] at ht⟩
    · exact Or.inr ⟨t,by rwa [abs_of_nonpos h] at ht⟩

theorem measureReal_norm_tail_bounds_of_neg_invariant
    (P : ProbabilityMeasure C(unitInterval, ℝ))
    (hSym : P.map (fun f : C(unitInterval, ℝ) ↦ -f) = P)
    {a : ℝ} (ha : 0 ≤ a) :
    let μ := (P:Measure C(unitInterval, ℝ))
    μ.real (pathAbove a) ≤ μ.real {f | a < ‖f‖} ∧
      μ.real {f | a < ‖f‖} ≤ 2*μ.real (pathAbove a) := by
  intro μ
  let E := pathAbove a
  let N (f : C(unitInterval, ℝ)) := -f
  let F := N ⁻¹' E
  have hN : Measurable N := continuous_neg.measurable
  have hF : μ.real F = μ.real E := by
    have h := congrArg (fun P : ProbabilityMeasure C(unitInterval, ℝ) ↦ (P:Measure _) E) hSym
    change μ.map N E = μ E at h
    rw [Measure.map_apply hN (measurableSet_pathAbove a)] at h
    exact congrArg ENNReal.toReal h
  rw [← pathAbove_union_neg_preimage_eq_norm_tail ha]
  change μ.real E ≤ μ.real (E ∪ F) ∧ μ.real (E ∪ F) ≤ 2*μ.real E
  refine ⟨measureReal_mono subset_union_left,(measureReal_union_le E F).trans_eq ?_⟩
  rw [hF,two_mul]

theorem measureReal_poissonSwitchBrownianBridgeSupremumLaw_tail_bounds {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-(2*a^2)/poissonSwitchVarianceRate) ≤
      (poissonSwitchBrownianBridgeSupremumLaw:Measure ℝ).real (Ioi a) ∧
      (poissonSwitchBrownianBridgeSupremumLaw:Measure ℝ).real (Ioi a) ≤
        2*Real.exp (-(2*a^2)/poissonSwitchVarianceRate) := by
  have h := measureReal_norm_tail_bounds_of_neg_invariant _ poissonSwitchBrownianBridgePathLaw_map_neg ha
  dsimp only at h
  rw [measureReal_poissonSwitchBrownianBridgePathLaw_crossing ha] at h
  have he : (poissonSwitchBrownianBridgeSupremumLaw:Measure ℝ).real (Ioi a) =
      (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).real {f | a < ‖f‖} := by
    exact congrArg ENNReal.toReal (Measure.map_apply continuous_norm.measurable measurableSet_Ioi)
  rw [he]
  exact h

end NHBandPoisson.PlanarPoissonSample
