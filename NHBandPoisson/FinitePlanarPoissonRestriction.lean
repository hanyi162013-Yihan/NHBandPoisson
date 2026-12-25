module

public import NHBandPoisson.FiniteWindowConfigurationState

/-! Restricting a finite Poisson configuration to a Borel set
restricts its intensity by the same set. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped CompactlySupported ENNReal

namespace NHBandPoisson.FinitePlanarPoisson

noncomputable section

def restrictState (B : Set ℂ) (p : State) : State :=
  windowState B (fun i : Finset.range p.1 ↦ p.2 i.val)

theorem measurable_restrictState {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (restrictState B) := by
  apply measurable_from_prod_countable_right
  intro n
  exact (measurable_windowState hB).comp (Measurable.of_eval fun i : Finset.range n ↦ measurable_pi_apply i.val)

theorem measure_configuration_restrictState {B : Set ℂ} (hB : MeasurableSet B) (p : State) :
    (configuration (restrictState B p)).measure=(configuration p).measure.restrict B :=
  measure_configuration_windowState_eq_restrict B hB (fun i : Finset.range p.1 ↦ p.2 i.val)

theorem laplace_configuration_restrictState {B : Set ℂ} (hB : MeasurableSet B) (p : State)
    (f : PlanarLaplaceTest) :
    (PlanarVagueMeasure.laplace (configuration (restrictState B p)) f:ℝ)=
      stateLaplace (B.indicator f.val) p := by
  change Real.exp (-PlanarVagueMeasure.testIntegral f.val (configuration (restrictState B p)))=_
  rw [PlanarVagueMeasure.testIntegral,measure_configuration_restrictState hB,← integral_indicator hB,
    measure_configuration,integral_finsetSum_measure (fun i _ ↦ integrable_dirac enorm_lt_top)]
  simp only [integral_dirac,stateLaplace]

/-- The restricted configuration is Poisson with the restricted intensity. -/
theorem map_stateLaw_restrictedConfiguration (σ : Measure ℂ) [IsFiniteMeasure σ]
    {B : Set ℂ} (hB : MeasurableSet B) :
    (stateLaw σ).map (configuration ∘ restrictState B)=(law (σ.restrict B):Measure PlanarVagueMeasure) := by
  let μ := (stateLaw σ).map (restrictState B)
  let hMap := continuous_configuration.measurable
  let ν : ProbabilityMeasure PlanarVagueMeasure :=
    ⟨μ.map configuration,(Measure.isProbabilityMeasure_map_iff hMap.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff (measurable_restrictState hB).aemeasurable).mpr inferInstance)⟩
  have hMapEq : (ν:Measure PlanarVagueMeasure)=(stateLaw σ).map (configuration ∘ restrictState B) :=
    Measure.map_map hMap (measurable_restrictState hB)
  have he : ν=law (σ.restrict B) := by
    apply PlanarVagueMeasure.probabilityMeasure_eq_of_laplace_of_innerRegular (μ:=ν) (ν:=law (σ.restrict B))
      (PlanarVagueMeasure.innerRegular_map_continuous μ continuous_configuration)
      (law_innerRegular (σ.restrict B))
    intro f
    have hL : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f:ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
    rw [hMapEq,integral_map (hMap.comp (measurable_restrictState hB)).aemeasurable hL.aestronglyMeasurable]
    simp_rw [Function.comp_apply,laplace_configuration_restrictState hB]
    have hf : Measurable (B.indicator (f.val:ℂ→ℝ)) :=
      (show Measurable (f.val:ℂ→ℝ) from f.val.continuous.measurable).indicator hB
    rw [integral_stateLaplace σ hf
      (fun z ↦ indicator_nonneg (fun y _ ↦ f.property y) z),integral_law_laplace]
    have he : (fun z ↦ 1-Real.exp (-B.indicator f.val z))=
        B.indicator (fun z ↦ 1-Real.exp (-f.val z)) := by
      funext z
      by_cases hz : z∈B <;> simp [hz]
    rw [he,integral_indicator hB]
  exact hMapEq.symm.trans (congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P:Measure PlanarVagueMeasure)) he)

theorem boundedWindow_volume_lt_top {B : Set ℂ} (hBb : Bornology.IsBounded B) : volume B<∞ := by
  obtain ⟨R,_,h⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  exact (measure_mono h).trans_lt measure_ball_lt_top

/-- The finite homogeneous Poisson law on a bounded Borel window. -/
noncomputable def windowLaw (B : Set ℂ) (hBb : Bornology.IsBounded B) :
    ProbabilityMeasure PlanarVagueMeasure :=
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact boundedWindow_volume_lt_top hBb⟩
  law ((volume : Measure ℂ).restrict B)


end

end NHBandPoisson.FinitePlanarPoisson
