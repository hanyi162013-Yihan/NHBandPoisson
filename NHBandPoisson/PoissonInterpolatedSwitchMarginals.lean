module

public import NHBandPoisson.PoissonInterpolatedSwitchPath
public import NHBandPoisson.PoissonCumulativeSwitchBrownianLaw

/-! Interpolation changes a cumulative count by at most the count
in the last unit window. Its finite-dimensional limits are therefore
unchanged under square-root normalization. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_abs_poissonInterpolatedCenteredSwitchPath_sub_le (n : ℕ) (t : unitInterval) :
    ∀ᵐ p ∂law, |poissonInterpolatedCenteredSwitchPath n p t-
        poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p| ≤
      (poissonUnitSwitchCount (⌊(t:ℝ)*(n:ℝ)⌋₊:ℝ) p:ℝ)/Real.sqrt (n:ℝ) := by
  let u := (t:ℝ)*(n:ℝ)
  let j := ⌊u⌋₊
  let L := 4/Real.pi
  have hu : 0 ≤ u := mul_nonneg t.2.1 (Nat.cast_nonneg _)
  have hn : u ≤ n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg n)
  have hj : (j:ℝ) ≤ u := Nat.floor_le hu
  have hU : u ≤ j+1 := (Nat.lt_floor_add_one _).le
  filter_upwards [ae_poissonLineSwitchCountReal_eq_unitSum j,
    ae_poissonLineSwitchCountReal_split (Nat.cast_nonneg j) hj,
    ae_poissonSwitchCountRealBetween_le_unit (j:ℝ) u hU] with p hSum hSplit hBound
  have hp : (∑ m ∈ Finset.range j, centeredPoissonUnitSwitchCount (m:ℝ) p) =
      poissonLineSwitchCountReal (j:ℝ) p-(j:ℝ)*L := by
    rw [hSum]
    simp only [centeredPoissonUnitSwitchCount,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,poissonUnitSwitchSum,L]
  let a := (u-(j:ℝ))*(poissonUnitSwitchCount (j:ℝ) p:ℝ)
  let b := poissonSwitchCountRealBetween (j:ℝ) u p
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hj) (Nat.cast_nonneg _)
  have hb : 0 ≤ b := by unfold b poissonSwitchCountRealBetween; positivity
  have hA : a ≤ (poissonUnitSwitchCount (j:ℝ) p:ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
  have hAbs : |a-b| ≤ (poissonUnitSwitchCount (j:ℝ) p:ℝ) :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hEq : poissonInterpolatedCenteredSwitchPath n p t-
      poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p = (a-b)/Real.sqrt (n:ℝ) := by
    rw [poissonCenteredSwitchIncrement_eq t.2.1 (Nat.cast_nonneg _) p,
      zero_mul,sub_zero]
    change unitMeshInterpolation n (fun m ↦ centeredPoissonUnitSwitchCount (m:ℝ) p)
      u/Real.sqrt (n:ℝ)-(poissonLineSwitchCountReal u p-L*u)/Real.sqrt (n:ℝ) = _
    rw [unitMeshInterpolation_eq_prefix _ hu hn,hp,← sub_div]
    change poissonLineSwitchCountReal u p = poissonLineSwitchCountReal (j:ℝ) p+b at hSplit
    rw [hSplit]
    congr 1
    unfold a centeredPoissonUnitSwitchCount L
    ring
  rw [hEq,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hAbs (Real.sqrt_nonneg _)

private theorem real_poissonInterpolatedCenteredSwitchPath_deviation_le
    (n : ℕ) (t : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    law.real {p | ε < |poissonInterpolatedCenteredSwitchPath n p t-
      poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p|} ≤ (4/Real.pi)/(ε*Real.sqrt (n:ℝ)) := by
  let j := ⌊(t:ℝ)*(n:ℝ)⌋₊
  let F (p : State) := (poissonUnitSwitchCount (j:ℝ) p:ℝ)/Real.sqrt (n:ℝ)
  have hF₀ : 0 ≤ᵐ[law] F := ae_of_all _ fun p ↦ by unfold F; positivity
  have hF : Integrable F law := ((memLp_real_poissonUnitSwitchCount (j:ℝ)).integrable (by norm_num)).div_const _
  have hCompare : ∀ᵐ p ∂law, p ∈ {p | ε < |poissonInterpolatedCenteredSwitchPath n p t-
      poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p|} → p ∈ {p | ε ≤ F p} := by
    filter_upwards [ae_abs_poissonInterpolatedCenteredSwitchPath_sub_le n t] with p hp
    exact fun h ↦ h.le.trans hp
  apply (ENNReal.toReal_mono (measure_ne_top law _) (measure_mono_ae hCompare)).trans
  have h := mul_meas_ge_le_integral_of_nonneg hF₀ hF ε
  change ε*law.real {p | ε ≤ F p} ≤ ∫ p, F p ∂law at h
  unfold F at h
  rw [integral_div,integral_poissonUnitSwitchCount] at h
  rw [mul_comm ε (Real.sqrt (n:ℝ)),← div_div]
  exact (le_div_iff₀ hε).mpr (by rw [mul_comm]; exact h)

def poissonInterpolatedSwitchPathEval {k : ℕ} (t : Fin k → unitInterval)
    (f : C(unitInterval, ℝ)) (i : Fin k) : ℝ := f (t i)

theorem continuous_poissonInterpolatedSwitchPathEval {k : ℕ} (t : Fin k → unitInterval) :
    Continuous (poissonInterpolatedSwitchPathEval t) :=
  continuous_pi fun i ↦ continuous_eval_const (t i)

set_option maxHeartbeats 4000000 in
theorem tendsto_poissonInterpolatedCenteredSwitchPathLaw_eval {k : ℕ}
    (t : Fin (k+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0) :
    Tendsto (fun n : ℕ ↦ (poissonInterpolatedCenteredSwitchPathLaw n).map
      (poissonInterpolatedSwitchPathEval t)) atTop
      (𝓝 (poissonCumulativeSwitchGaussianLimitLaw (fun i ↦ (t i:ℝ)))) := by
  let s (i : Fin (k+1)) := (t i:ℝ)
  have hs : Monotone s := fun _ _ h ↦ hT h
  have hs₀ : s 0 = 0 := by unfold s; rw [h₀]; rfl
  have hLaw := (tendsto_poissonCenteredSwitchCumulativeFamilyLaw s hs hs₀).comp tendsto_natCast_atTop_atTop
  let F (n : ℕ) (p : State) (i : Fin (k+1)) := poissonCenteredSwitchIncrement 0 (s i) (n:ℝ) p
  let G (n : ℕ) (p : State) := poissonInterpolatedSwitchPathEval t (poissonInterpolatedCenteredSwitchPath n p)
  have hF n : Measurable (F n) := Measurable.of_eval fun i ↦ measurable_poissonCenteredSwitchIncrement _ _ _
  have hG n : Measurable (G n) := (continuous_poissonInterpolatedSwitchPathEval t).measurable.comp
    (measurable_poissonInterpolatedCenteredSwitchPath n)
  have h := tendsto_observationLaw_of_dist_tendsto_zero (fun _ : ℕ ↦ law) hF hG hLaw
  have hClose : ∀ ε > 0, Tendsto (fun n : ℕ ↦ law.real {p | ε < dist (F n p) (G n p)}) atTop (𝓝 0) := by
    intro ε hε
    let E (n : ℕ) (i : Fin (k+1)) := {p | ε < |G n p i-F n p i|}
    have hSub n : {p | ε < dist (F n p) (G n p)} ⊆ ⋃ i, E n i := by
      intro p hp
      by_contra hn
      apply (show ε < dist (F n p) (G n p) from hp).not_ge
      apply (dist_pi_le_iff hε.le).mpr
      intro i
      rw [dist_comm,Real.dist_eq]
      exact le_of_not_gt (fun h ↦ hn (mem_iUnion.mpr ⟨i,h⟩))
    have hUpper n : law.real {p | ε < dist (F n p) (G n p)} ≤
        (k+1:ℝ)*((4/Real.pi)/(ε*Real.sqrt (n:ℝ))) := by
      apply ((measureReal_mono (hSub n)).trans (measureReal_iUnion_fintype_le _)).trans
      calc
        _ ≤ ∑ _ : Fin (k+1), (4/Real.pi)/(ε*Real.sqrt (n:ℝ)) :=
          Finset.sum_le_sum (fun i _ ↦ real_poissonInterpolatedCenteredSwitchPath_deviation_le n (t i) hε)
        _ = _ := by simp
    have hTend : Tendsto (fun n : ℕ ↦ ε*Real.sqrt (n:ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
    have hBound := (hTend.const_div_atTop (4/Real.pi)).const_mul (k+1:ℝ)
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hUpper (by simpa only [mul_zero] using hBound)
  apply (h hClose).congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  change law.map (G n) =
    (law.map (poissonInterpolatedCenteredSwitchPath n)).map (poissonInterpolatedSwitchPathEval t)
  rw [Measure.map_map (continuous_poissonInterpolatedSwitchPathEval t).measurable
    (measurable_poissonInterpolatedCenteredSwitchPath n)]
  rfl

end NHBandPoisson.PlanarPoissonSample
