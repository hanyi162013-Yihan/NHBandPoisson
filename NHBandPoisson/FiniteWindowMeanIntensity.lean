module

public import NHBandPoisson.FiniteWindowConfigurationState

/-! The first intensity of a finite configuration restricted to a
window, and the intensity contributed by samples with exactly one hit. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

noncomputable section

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

def meanWindowIntensity (μ : Measure Ω) (X : Ω→J→ℂ) (B : Set ℂ) : Measure ℂ :=
  ∑ j, (μ.map (fun ω ↦ X ω j)).restrict B

instance (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω→J→ℂ) (B : Set ℂ) :
    IsFiniteMeasure (meanWindowIntensity μ X B) :=
  inferInstanceAs (IsFiniteMeasure (∑ j,(μ.map (fun ω ↦ X ω j)).restrict B))

theorem measurable_finitePointWindowCount {X : Ω→J→ℂ} (hX : Measurable X)
    {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (fun ω ↦ finitePointWindowCount (X ω) B) := by
  have he : Measurable (fun ω ↦ (windowState B (X ω)).1) :=
    measurable_fst.comp ((measurable_windowState hB).comp hX)
  simp only [windowState_count] at he
  exact he

theorem integrable_finitePointWindowCount_real (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω→J→ℂ} (hX : Measurable X) {B : Set ℂ} (hB : MeasurableSet B) :
    Integrable (fun ω ↦ (finitePointWindowCount (X ω) B:ℝ)) μ := by
  classical
  have hMeas : Measurable (fun ω ↦ (finitePointWindowCount (X ω) B:ℝ)) := (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_finitePointWindowCount hX hB)
  apply Integrable.of_bound hMeas.aestronglyMeasurable (Fintype.card J)
  apply ae_of_all
  intro ω
  change ‖(finitePointWindowCount (X ω) B:ℝ)‖≤Fintype.card J
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.card_filter_le (s:=Finset.univ) (p:=fun j ↦ X ω j∈B))

set_option maxHeartbeats 1100000 in
theorem meanWindowIntensity_apply_eq_lintegral (μ : Measure Ω)
    {X : Ω→J→ℂ} (hX : Measurable X) {B T : Set ℂ} (hB : MeasurableSet B) (hT : MeasurableSet T) :
    meanWindowIntensity μ X B T=∫⁻ ω,(finitePointWindowCount (X ω) (T∩B):ℝ≥0∞) ∂μ := by
  classical
  let U (j : J) := {ω | X ω j∈T∩B}
  have hU (j : J) : MeasurableSet (U j) := (hT.inter hB).preimage (hX.eval (a:=j))
  have hTerm (ω : Ω) :
      (finitePointWindowCount (X ω) (T∩B):ℝ≥0∞)=∑ j,(U j).indicator (fun _ : Ω ↦ (1:ℝ≥0∞)) ω := by
    unfold finitePointWindowCount
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : X ω j∈T∩B
    · have hu : ω∈U j := h
      simp only [ite_eq_left h,Nat.cast_one,Set.indicator_of_mem hu]
    · have hu : ω∉U j := h
      simp only [ite_eq_right h,Nat.cast_zero,Set.indicator_of_notMem hu]
  simp_rw [hTerm]
  unfold meanWindowIntensity
  rw [Measure.finsetSum_apply _ _ _,lintegral_finsetSum _ (fun j _ ↦ measurable_const.indicator (hU j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.restrict_apply hT,Measure.map_apply (hX.eval (a:=j)) (hT.inter hB)]
  change μ (U j)=∫⁻ ω,(U j).indicator (fun _ : Ω ↦ (1:ℝ≥0∞)) ω ∂μ
  rw [show (fun _ : Ω ↦ (1:ℝ≥0∞))=(1:Ω→ℝ≥0∞) from rfl,lintegral_indicator_one (hU j)]

theorem meanWindowIntensity_real_apply (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω→J→ℂ} (hX : Measurable X) {B T : Set ℂ} (hB : MeasurableSet B) (hT : MeasurableSet T) :
    (meanWindowIntensity μ X B).real T=∫ ω,(finitePointWindowCount (X ω) (T∩B):ℝ) ∂μ := by
  rw [measureReal_def,meanWindowIntensity_apply_eq_lintegral μ hX hB hT]
  have hM : Measurable (fun ω ↦ (finitePointWindowCount (X ω) (T∩B):ℝ≥0∞)) :=
    (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ≥0∞))).comp
    (measurable_finitePointWindowCount hX (hT.inter hB))
  have he := integral_toReal hM.aemeasurable
    (ae_of_all μ fun _ ↦ ENNReal.natCast_lt_top _)
  simpa only [ENNReal.toReal_natCast] using he.symm

theorem meanWindowIntensity_real_univ (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω→J→ℂ} (hX : Measurable X) {B : Set ℂ} (hB : MeasurableSet B) :
    (meanWindowIntensity μ X B).real univ=∫ ω,(finitePointWindowCount (X ω) B:ℝ) ∂μ := by
  rw [meanWindowIntensity_real_apply μ hX hB MeasurableSet.univ,univ_inter]

set_option maxHeartbeats 1250000 in
theorem oneHitIntensity_windowState_le_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω→J→ℂ} (hX : Measurable X) {B : Set ℂ} (hB : MeasurableSet B) :
    oneHitIntensity μ (windowState B ∘ X)≤meanWindowIntensity μ X B := by
  apply Measure.le_iff.mpr
  intro T hT
  let Y := windowState B ∘ X
  let Z (ω : Ω) := (Y ω).2 0
  let H : Set Ω := {ω | (Y ω).1=1}
  let A := Z ⁻¹' T ∩ H
  have hY : Measurable Y := (measurable_windowState hB).comp hX
  have hH : MeasurableSet H := (measurableSet_singleton (1:ℕ)).preimage (measurable_fst.comp hY)
  have hZ : Measurable Z := (measurable_pi_apply 0).comp (measurable_snd.comp hY)
  have hA : MeasurableSet A := (hT.preimage hZ).inter hH
  change ((μ.restrict H).map Z) T≤_
  rw [Measure.map_apply hZ hT,Measure.restrict_apply (hT.preimage hZ),
    show μ (Z ⁻¹' T∩H)=μ A from rfl,← lintegral_indicator_one hA,
    meanWindowIntensity_apply_eq_lintegral μ hX hB hT]
  apply lintegral_mono
  intro ω
  by_cases hω : ω∈A
  · have hOne : configuration (Y ω)=PlanarVagueMeasure.single (Z ω) := by
      have he : Y ω=(1,(Y ω).2) := Prod.ext hω.2 rfl
      rw [he,configuration_one]
    have he : (finitePointWindowCount (X ω) (T∩B):ℝ≥0∞)=1 := by
      rw [← measure_ofFinite_eq_windowCount (X ω) (hT.inter hB),← Measure.restrict_apply hT,
        ← measure_configuration_windowState_eq_restrict B hB]
      change (configuration (Y ω)).measure T=1
      rw [hOne]
      exact Measure.dirac_apply_of_mem hω.1
    rw [Set.indicator_of_mem hω,Pi.one_apply]
    change 1≤(finitePointWindowCount (X ω) (T∩B):ℝ≥0∞)
    rw [he]
  · rw [Set.indicator_of_notMem hω]
    exact zero_le

end

end NHBandPoisson.FinitePlanarPoisson
