module

public import NHBandPoisson.PoissonSwitchCountVarianceBound
public import NHBandPoisson.FiniteIntegerLagSum

/-! The switch-count variance per unit length converges to the
absolutely convergent stationary covariance series. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

private def realUnitSwitchReadout (a : ℝ) (Q : LocallyFiniteBorelObservation ℝ) : ℝ :=
  ((⌊(Q.measure (Ioo a (a+1))).toReal⌋₊ : ℕ):ℝ)

private theorem measurable_realUnitSwitchReadout (a : ℝ) : Measurable (realUnitSwitchReadout a) :=
  (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
    (Nat.measurable_floor.comp
      ((Measure.measurable_coe measurableSet_Ioo).comp LocallyFiniteBorelObservation.measurable_measure).ennreal_toReal)

private theorem realUnitSwitchReadout_translate (a b : ℝ) (Q : LocallyFiniteBorelObservation ℝ) :
    realUnitSwitchReadout (b-a) (translateLineSwitchObservation a Q) = realUnitSwitchReadout b Q := by
  unfold realUnitSwitchReadout
  have hM : (translateLineSwitchObservation a Q).measure (Ioo (b-a) (b-a+1)) =
      Q.measure (Ioo b (b+1)) := by
    change (Q.measure.map (fun t : ℝ ↦ t-a)) (Ioo (b-a) (b-a+1)) = _
    rw [Measure.map_apply (f := fun t : ℝ ↦ t-a) (measurable_id.sub_const a) measurableSet_Ioo]
    congr 1
    ext t
    change (b-a < t-a ∧ t-a < b-a+1) ↔ (b < t ∧ t < b+1)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [hM]

theorem covariance_poissonUnitSwitchCount_translate (a b : ℝ) :
    cov[(fun p ↦ (poissonUnitSwitchCount a p:ℝ)), (fun p ↦ (poissonUnitSwitchCount b p:ℝ));law] =
      cov[(fun p ↦ (poissonUnitSwitchCount 0 p:ℝ)), (fun p ↦ (poissonUnitSwitchCount (b-a) p:ℝ));law] := by
  let G := poissonLineSwitchObservation
  let E := translateLineSwitchObservation a ∘ G
  let F := realUnitSwitchReadout 0
  let H := realUnitSwitchReadout (b-a)
  have hG : Measurable G := measurable_poissonLineSwitchObservation
  have hT := measurable_translateLineSwitchObservation a
  have hE : Measurable E := hT.comp hG
  have hF : Measurable F := measurable_realUnitSwitchReadout 0
  have hH : Measurable H := measurable_realUnitSwitchReadout (b-a)
  have hLaw : law.map E = law.map G := by
    change law.map (translateLineSwitchObservation a ∘ G) = _
    rw [← Measure.map_map hT hG,map_law_translateLineSwitchObservation]
  have hA : F ∘ E = fun p ↦ (poissonUnitSwitchCount a p:ℝ) := by
    funext p
    have he := realUnitSwitchReadout_translate a a (G p)
    rw [sub_self] at he
    exact he
  have hB : H ∘ E = fun p ↦ (poissonUnitSwitchCount b p:ℝ) :=
    funext fun p ↦ realUnitSwitchReadout_translate a b (G p)
  rw [← hA,← hB,← covariance_map hF.aestronglyMeasurable hH.aestronglyMeasurable hE.aemeasurable,
    hLaw,covariance_map hF.aestronglyMeasurable hH.aestronglyMeasurable hG.aemeasurable]
  rfl

def poissonUnitSwitchLagCovariance (k : ℤ) : ℝ :=
  cov[(fun p ↦ (poissonUnitSwitchCount 0 p:ℝ)),(fun p ↦ (poissonUnitSwitchCount (k:ℝ) p:ℝ));law]

theorem summable_abs_poissonUnitSwitchLagCovariance :
    Summable (fun k ↦ |poissonUnitSwitchLagCovariance k|) := by
  obtain ⟨C,hC,hCov⟩ := exists_abs_covariance_poissonUnitSwitchCount_le_exp
  refine (summable_switchCovarianceEnvelope C).of_nonneg_of_le (fun _ ↦ abs_nonneg _) ?_
  intro k
  have h := hCov 0 (k:ℝ)
  simpa only [poissonUnitSwitchLagCovariance,dist_zero_left,Real.norm_eq_abs] using h

def poissonSwitchVarianceRate : ℝ := ∑' k : ℤ, poissonUnitSwitchLagCovariance k

theorem variance_poissonLineSwitchCountReal_nat_eq_lagSum (n : ℕ) :
    Var[poissonLineSwitchCountReal (n:ℝ);law] =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, poissonUnitSwitchLagCovariance ((j:ℤ)-(i:ℤ)) := by
  rw [variance_congr (ae_poissonLineSwitchCountReal_eq_unitSum n),
    ← covariance_self (memLp_poissonUnitSwitchSum n).aemeasurable]
  unfold poissonUnitSwitchSum
  rw [covariance_fun_sum_fun_sum' (fun (i : ℕ) _ ↦ memLp_real_poissonUnitSwitchCount (i:ℝ))
    (fun (j : ℕ) _ ↦ memLp_real_poissonUnitSwitchCount (j:ℝ))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [covariance_poissonUnitSwitchCount_translate,poissonUnitSwitchLagCovariance,
    Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem tendsto_poissonLineSwitchCountReal_varianceRate_nat :
    Tendsto (fun n : ℕ ↦ Var[poissonLineSwitchCountReal (n:ℝ);law]/(n:ℝ))
      atTop (𝓝 poissonSwitchVarianceRate) := by
  apply (tendsto_average_sum_integer_lags summable_abs_poissonUnitSwitchLagCovariance).congr
  intro n
  rw [variance_poissonLineSwitchCountReal_nat_eq_lagSum]

theorem poissonSwitchVarianceRate_nonneg : 0 ≤ poissonSwitchVarianceRate :=
  le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_poissonLineSwitchCountReal_varianceRate_nat
    (Eventually.of_forall fun n ↦ div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg n))

end PlanarPoissonSample

end NHBandPoisson
