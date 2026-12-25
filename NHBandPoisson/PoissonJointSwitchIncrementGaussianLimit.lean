module

public import NHBandPoisson.PoissonSwitchIncrementCoupling
public import NHBandPoisson.CenteredFiniteFamilyLawComparison
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! Counts on any finite family of disjoint macroscopic intervals
converge jointly to independent centered Gaussian increments. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw)

def poissonCenteredSwitchIncrementFamilyLaw {I : Type*} (a b : I → ℝ) (r : ℝ) :
    ProbabilityMeasure (I → ℝ) :=
  observationLaw law (Measurable.of_eval fun i ↦ measurable_poissonCenteredSwitchIncrement (a i) (b i) r)

def poissonJointSwitchIncrementGaussianLimitLaw {I : Type*} [Fintype I] (a b : I → ℝ) :
    ProbabilityMeasure (I → ℝ) :=
  ProbabilityMeasure.pi (fun i ↦ poissonSwitchIncrementGaussianLimitLaw (b i-a i))

set_option maxHeartbeats 8000000 in
private theorem tendsto_poissonCenteredSwitchIncrementFamilyLaw_sequence {I : Type} [Fintype I]
    (a b : I → ℝ) (hA : ∀ i, 0 ≤ a i) (hAB : ∀ i, a i ≤ b i)
    (hSep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (r : ℕ → ℝ) (hR₀ : ∀ n, 0 ≤ r n) (hR : Tendsto r atTop atTop) :
    Tendsto (fun n ↦ poissonCenteredSwitchIncrementFamilyLaw a b (r n)) atTop
      (𝓝 (poissonJointSwitchIncrementGaussianLimitLaw a b)) := by
  obtain ⟨P,hP,hQ,hVar⟩ := exists_poissonSwitchIncrementCouplings a b hA hAB hSep r hR₀ hR
  have (n : ℕ) : IsProbabilityMeasure (P n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hP n ▸ inferInstance)
  let Ω := State × (I → FinitePlanarPoisson.State)
  let ρ (n : ℕ) (i : I) := stateLaw (poissonSwitchTrimIntensity (a i) (b i) (r n))
  have (n : ℕ) (i : I) : IsProbabilityMeasure (ρ n i) :=
    inferInstanceAs (IsProbabilityMeasure (stateLaw (poissonSwitchTrimIntensity (a i) (b i) (r n))))
  let π (n : ℕ) : MeasurePreserving Prod.fst (P n) law := ⟨measurable_fst,hP n⟩
  let τ (n : ℕ) : MeasurePreserving Prod.snd (P n) (Measure.pi (ρ n)) := ⟨measurable_snd,hQ n⟩
  let X (n : ℕ) (i : I) (p : Ω) := poissonSwitchIncrementScaled (a i) (b i) (r n) p.1
  let Y (n : ℕ) (i : I) (p : Ω) := poissonClippedTrimmedSwitchCountScaled (a i) (b i) (r n) (p.2 i)
  have hX n i : Measurable (X n i) := (measurable_poissonSwitchIncrementScaled _ _ _).comp measurable_fst
  have hY n i : Measurable (Y n i) :=
    (measurable_poissonClippedTrimmedSwitchCountScaled _ _ _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hXL n i : MemLp (X n i) 2 (P n) :=
    ((memLp_poissonSwitchCountRealBetween (mul_nonneg (hA i) (hR₀ n))
      (mul_le_mul_of_nonneg_right (hAB i) (hR₀ n))).const_mul _).comp_measurePreserving (π n)
  have hYL n i : MemLp (Y n i) 2 (P n) :=
    memLp_poissonClippedTrimmedSwitchCountScaled_comp ((measurable_pi_apply i).comp measurable_snd) _ _ _
  let A (n : ℕ) (i : I) := observationLaw (P n) (measurable_centeredObservation (μ:=P n) (hX n i))
  let B (n : ℕ) (i : I) := observationLaw (P n) (measurable_centeredObservation (μ:=P n) (hY n i))
  have hAeq (n : ℕ) (i : I) : A n i = poissonCenteredSwitchIncrementLaw (a i) (b i) (r n) := by
    apply ProbabilityMeasure.toMeasure_injective
    have h := measurable_poissonSwitchIncrementScaled (a i) (b i) (r n)
    change (P n).map (centeredObservation (P n) (poissonSwitchIncrementScaled (a i) (b i) (r n) ∘ Prod.fst)) =
      law.map (poissonCenteredSwitchIncrement (a i) (b i) (r n))
    rw [centeredObservation_comp_measurePreserving (π n) h,
      ← Measure.map_map (measurable_centeredObservation (μ:=law) h) measurable_fst,hP n]
    rfl
  have hBLim (i : I) : Tendsto (fun n ↦ B n i) atTop (𝓝 (poissonSwitchIncrementGaussianLimitLaw (b i-a i))) := by
    have hALim : Tendsto (fun n ↦ A n i) atTop (𝓝 (poissonSwitchIncrementGaussianLimitLaw (b i-a i))) := by
      simp_rw [hAeq]
      exact (tendsto_poissonCenteredSwitchIncrementLaw (hAB i)).comp hR
    exact tendsto_centeredObservationLaw_of_variance_sub P (fun n ↦ hX n i) (fun n ↦ hY n i)
      (fun n ↦ hXL n i) (fun n ↦ hYL n i) (hVar i) hALim
  let U (n : ℕ) (p : Ω) (i : I) := centeredObservation (P n) (X n i) p
  let V (n : ℕ) (p : Ω) (i : I) := centeredObservation (P n) (Y n i) p
  have hU n : Measurable (U n) := Measurable.of_eval fun i ↦ measurable_centeredObservation (hX n i)
  have hV n : Measurable (V n) := Measurable.of_eval fun i ↦ measurable_centeredObservation (hY n i)
  have hVe (n : ℕ) : observationLaw (P n) (hV n) = ProbabilityMeasure.pi (B n) := by
    let f (i : I) (q : FinitePlanarPoisson.State) :=
      poissonClippedTrimmedSwitchCountScaled (a i) (b i) (r n) q-(∫ p, Y n i p ∂P n)
    have hf i : Measurable (f i) := (measurable_poissonClippedTrimmedSwitchCountScaled _ _ _).sub_const _
    let F (q : I → FinitePlanarPoisson.State) (i : I) := f i (q i)
    have hF : Measurable F := Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i)
    have hOne (i : I) : (B n i : Measure ℝ) = (ρ n i).map (f i) := by
      let e : MeasurePreserving (fun p : Ω ↦ p.2 i) (P n) (ρ n i) :=
        (measurePreserving_eval (ρ n) i).comp (τ n)
      change (P n).map (f i ∘ fun p : Ω ↦ p.2 i) = _
      rw [← Measure.map_map (hf i) e.measurable,e.map_eq]
    apply ProbabilityMeasure.toMeasure_injective
    change (P n).map (F ∘ Prod.snd) = Measure.pi (fun i ↦ (B n i : Measure ℝ))
    rw [← Measure.map_map hF measurable_snd,(τ n).map_eq,
      Measure.pi_map_pi (fun i ↦ (hf i).aemeasurable)]
    simp_rw [hOne]
  have hBL : Tendsto (fun n ↦ B n) atTop (𝓝 (fun i ↦ poissonSwitchIncrementGaussianLimitLaw (b i-a i))) :=
    tendsto_pi_nhds.mpr hBLim
  have hVL : Tendsto (fun n ↦ observationLaw (P n) (hV n)) atTop
      (𝓝 (poissonJointSwitchIncrementGaussianLimitLaw a b)) := by
    simp_rw [hVe]
    exact ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hBL
  have hDiff (i : I) : Tendsto (fun n ↦ Var[Y n i-X n i;P n]) atTop (𝓝 0) := by
    refine (hVar i).congr fun n ↦ ?_
    change Var[X n i-Y n i;P n] = Var[Y n i-X n i;P n]
    rw [show Y n i-X n i = -(X n i-Y n i) by abel,variance_neg]
  have hUL := tendsto_centeredFamilyLaw_of_variance_sub P hY hX hYL hXL hDiff hVL
  refine hUL.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let G (p : State) (i : I) := poissonCenteredSwitchIncrement (a i) (b i) (r n) p
  have hG : Measurable G := Measurable.of_eval fun i ↦ measurable_poissonCenteredSwitchIncrement _ _ _
  have hRead : U n = G ∘ Prod.fst := by
    funext p i
    exact congrFun (centeredObservation_comp_measurePreserving (π n)
      (measurable_poissonSwitchIncrementScaled (a i) (b i) (r n))) p
  change (P n).map (U n) = law.map G
  rw [hRead,← Measure.map_map hG measurable_fst,hP n]

theorem tendsto_poissonCenteredSwitchIncrementFamilyLaw {I : Type} [Fintype I]
    (a b : I → ℝ) (hA : ∀ i, 0 ≤ a i) (hAB : ∀ i, a i ≤ b i)
    (hSep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    Tendsto (poissonCenteredSwitchIncrementFamilyLaw a b) atTop
      (𝓝 (poissonJointSwitchIncrementGaussianLimitLaw a b)) := by
  apply Filter.tendsto_of_seq_tendsto
  intro r hr
  let s (n : ℕ) := max (r n) 0
  have hs : Tendsto s atTop atTop := tendsto_atTop_mono (fun _ ↦ le_max_left _ _) hr
  apply (tendsto_poissonCenteredSwitchIncrementFamilyLaw_sequence a b hA hAB hSep s
    (fun _ ↦ le_max_right _ _) hs).congr'
  filter_upwards [hr.eventually (eventually_ge_atTop (0:ℝ))] with n hn
  rw [show s n = r n from max_eq_left hn]
  rfl

end NHBandPoisson.PlanarPoissonSample
