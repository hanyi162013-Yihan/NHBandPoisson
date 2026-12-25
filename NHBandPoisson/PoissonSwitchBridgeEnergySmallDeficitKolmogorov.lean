module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficit
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficitTotalVariation
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaWorstTail

/-! Sharp Kolmogorov distance for the conditional switch-bridge deficit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem abs_measureReal_univ_sub_le_tvDist {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    |P.real univ-Q.real univ| ≤ tvDist P Q := by
  have hP := tvDist_triangle P Q 0
  have hQ := tvDist_triangle Q P 0
  rw [tvDist_comm Q P] at hQ
  simp only [tvDist_zero_right] at hP hQ
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem abs_probReal_sub_le_half_tvDist {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set X} (hs : MeasurableSet s) :
    |P.real s-Q.real s| ≤ tvDist P Q/2 := by
  have h₁ := abs_measureReal_univ_sub_le_tvDist (P.restrict s) (Q.restrict s)
  have h₂ := abs_measureReal_univ_sub_le_tvDist (P.restrict sᶜ) (Q.restrict sᶜ)
  simp only [measureReal_def,Measure.restrict_apply_univ] at h₁ h₂
  change |P.real s-Q.real s| ≤ _ at h₁
  change |P.real sᶜ-Q.real sᶜ| ≤ _ at h₂
  rw [probReal_compl_eq_one_sub hs,probReal_compl_eq_one_sub hs,
    show 1-P.real s-(1-Q.real s) = -(P.real s-Q.real s) by ring,abs_neg] at h₂
  linarith [tvDist_restrict_add_compl (μ:=P) (ν:=Q) hs]

theorem kolmogorovDistance_le_half_tvDist (P Q : ProbabilityMeasure ℝ) :
    kolmogorovDistance P Q ≤ tvDist (P : Measure ℝ) (Q : Measure ℝ)/2 := by
  unfold kolmogorovDistance
  exact ciSup_le fun _ ↦ abs_probReal_sub_le_half_tvDist _ _ measurableSet_Ioi

theorem abs_kolmogorovDistance_sub_le_of_uniform_tails (P Q R : ProbabilityMeasure ℝ) {δ : ℝ}
    (h : ∀ t : ℝ, |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)| ≤ δ) :
    |kolmogorovDistance P R-kolmogorovDistance Q R| ≤ δ := by
  have hP : kolmogorovDistance P R ≤ δ+kolmogorovDistance Q R := by
    unfold kolmogorovDistance at ⊢
    apply ciSup_le
    intro t
    exact (abs_sub_le ((P : Measure ℝ).real (Ioi t)) ((Q : Measure ℝ).real (Ioi t))
      ((R : Measure ℝ).real (Ioi t))).trans
      (add_le_add (h t) (abs_probability_tail_difference_le_kolmogorovDistance Q R t))
  have hQ : kolmogorovDistance Q R ≤ δ+kolmogorovDistance P R := by
    unfold kolmogorovDistance at ⊢
    apply ciSup_le
    intro t
    refine (abs_sub_le ((Q : Measure ℝ).real (Ioi t)) ((P : Measure ℝ).real (Ioi t))
      ((R : Measure ℝ).real (Ioi t))).trans (add_le_add ?_
      (abs_probability_tail_difference_le_kolmogorovDistance P R t))
    rw [abs_sub_comm]
    exact h t
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem tendsto_kolmogorovDistance_lowerTailDeficitLaw_exponential_div
    {β : ℝ} (hβ : 0 < β) (P : ℝ → ProbabilityMeasure ℝ)
    (hTV : Tendsto (fun x : ℝ ↦
      tvDist (P x : Measure ℝ) (exponentialLowerTailDeficitLimitLaw β hβ)/x)
      (𝓝[>] (0:ℝ)) (𝓝 ((8/β)*Real.exp (-2))))
    (hTail : ∀ t ≥ (0:ℝ), Tendsto (fun x : ℝ ↦
      ((P x : Measure ℝ).real (Ioi t)-Real.exp (-β*t))/x)
      (𝓝[>] (0:ℝ)) (𝓝 (-(β*t^2)*Real.exp (-β*t)))) :
    Tendsto (fun x : ℝ ↦ kolmogorovDistance (P x) (exponentialLowerTailDeficitLimitLaw β hβ)/x)
      (𝓝[>] (0:ℝ)) (𝓝 ((4/β)*Real.exp (-2))) := by
  let Q := exponentialLowerTailDeficitLimitLaw β hβ
  let t := 2/β
  have ht : 0 ≤ t := by unfold t; positivity
  have hX : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hU := hTV.div_const 2
  rw [show ((8/β)*Real.exp (-2))/2 = (4/β)*Real.exp (-2) by ring] at hU
  have hL := (hTail t ht).abs
  have hExp : -β*t = -2 := by unfold t; field_simp
  have hVal : |-(β*t^2)*Real.exp (-β*t)| = (4/β)*Real.exp (-2) := by
    rw [hExp,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
    unfold t
    field_simp
    ring
  rw [hVal] at hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [hX] with x hx
    have he : (Q : Measure ℝ).real (Ioi t) = Real.exp (-β*t) := by
      rw [measureReal_exponentialLowerTailDeficitLimitLaw_Ioi hβ,ite_eq_left ht]
    rw [abs_div,abs_of_pos hx,← he]
    exact div_le_div_of_nonneg_right (abs_probability_tail_difference_le_kolmogorovDistance (P x) Q t) hx.le
  · filter_upwards [hX] with x hx
    have h := div_le_div_of_nonneg_right (kolmogorovDistance_le_half_tvDist (P x) Q) hx.le
    change kolmogorovDistance (P x) Q/x ≤ (tvDist (P x : Measure ℝ) (Q : Measure ℝ)/x)/2
    exact h.trans_eq (by ring)

namespace PlanarPoissonSample

theorem poissonSwitchBridgeEnergyRawLaw_smallDeficit_kolmogorovLimit :
    let β := poissonSwitchVarianceRate/8
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    Tendsto (fun x : ℝ ↦ kolmogorovDistance (lowerTailDeficitLaw poissonSwitchBridgeEnergyRawLaw x)
      (exponentialLowerTailDeficitLimitLaw β hβ)/x)
      (𝓝[>] (0:ℝ)) (𝓝 ((4/β)*Real.exp (-2))) :=
  tendsto_kolmogorovDistance_lowerTailDeficitLaw_exponential_div _ _
    poissonSwitchBridgeEnergyRawLaw_smallDeficit_densityLimit.2.2
    poissonSwitchBridgeEnergyRawLaw_smallDeficit_limit.2

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_kolmogorovLimit :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    Tendsto (fun x : ℝ ↦ kolmogorovDistance (lowerTailDeficitLaw poissonCountNormalizedSwitchBridgeEnergyLimitLaw x)
      (exponentialLowerTailDeficitLimitLaw β hβ)/x)
      (𝓝[>] (0:ℝ)) (𝓝 ((4/β)*Real.exp (-2))) :=
  tendsto_kolmogorovDistance_lowerTailDeficitLaw_exponential_div _ _
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_densityLimit.2.2
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_limit.2

end PlanarPoissonSample

end NHBandPoisson
