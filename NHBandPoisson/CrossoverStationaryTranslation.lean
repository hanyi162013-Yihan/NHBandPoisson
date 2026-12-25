module

public import NHBandPoisson.CrossoverDiskTranslationAverage
public import NHBandPoisson.PoissonGaussianTranslationCancellation
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space

/-! For a stationary configuration law, translations act strongly
continuously on square-integrable observables. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

variable {μ : Measure PlanarVagueMeasure}

def crossoverConfigurationTranslationMap (a : ℂ) : C(PlanarVagueMeasure,PlanarVagueMeasure) :=
  ⟨PlanarVagueMeasure.translate a,PlanarVagueMeasure.continuous_translate_fixed a⟩

theorem continuous_crossoverConfigurationTranslationMap :
    Continuous crossoverConfigurationTranslationMap :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (PlanarVagueMeasure.continuous_translate_joint.comp continuous_swap)

def crossoverStationaryTranslation (μ : Measure PlanarVagueMeasure)
    (hμ : ∀ a : ℂ,μ.map (PlanarVagueMeasure.translate a)=μ) (a : ℂ) :
    Lp ℝ 2 μ→L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ (p:=2) (E:=ℝ) ℝ (PlanarVagueMeasure.translate a)
    ⟨(PlanarVagueMeasure.continuous_translate_fixed a).measurable,hμ a⟩).toContinuousLinearMap

theorem crossoverStationaryTranslation_norm_le
    (hμ : ∀ a : ℂ,μ.map (PlanarVagueMeasure.translate a)=μ) (a : ℂ) :
    ‖crossoverStationaryTranslation μ hμ a‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp [crossoverStationaryTranslation]

theorem continuous_crossoverStationaryTranslation [μ.InnerRegularCompactLTTop] [IsFiniteMeasure μ]
    (hμ : ∀ a : ℂ,μ.map (PlanarVagueMeasure.translate a)=μ) (x : Lp ℝ 2 μ) :
    Continuous (fun a ↦ crossoverStationaryTranslation μ hμ a x) := by
  have hPres (a : ℂ) : MeasurePreserving (crossoverConfigurationTranslationMap a) μ μ :=
    ⟨(PlanarVagueMeasure.continuous_translate_fixed a).measurable,hμ a⟩
  exact continuous_const.compMeasurePreservingLp continuous_crossoverConfigurationTranslationMap
    hPres (by simp)

theorem crossoverStationaryTranslation_add
    (hμ : ∀ a : ℂ,μ.map (PlanarVagueMeasure.translate a)=μ)
    (a b : ℂ) (x : Lp ℝ 2 μ) :
    crossoverStationaryTranslation μ hμ a (crossoverStationaryTranslation μ hμ b x)=
      crossoverStationaryTranslation μ hμ (a+b) x := by
  have hPres (s : ℂ) : MeasurePreserving (PlanarVagueMeasure.translate s) μ μ :=
    ⟨(PlanarVagueMeasure.continuous_translate_fixed s).measurable,hμ s⟩
  change Lp.compMeasurePreserving _ (hPres a) (Lp.compMeasurePreserving _ (hPres b) x)=
    Lp.compMeasurePreserving _ (hPres (a+b)) x
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hCongr {f g : PlanarVagueMeasure→PlanarVagueMeasure}
      (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ) (h : f=g) :
      Lp.compMeasurePreserving f hf x=Lp.compMeasurePreserving g hg x := by
    subst g
    rfl
  exact hCongr _ _ (funext fun p ↦ by
    simpa only [Function.comp_apply,add_comm b a] using PlanarVagueMeasure.translate_translate b a p)

theorem tendsto_crossoverStationaryTranslation_diskAverage
    [μ.InnerRegularCompactLTTop] [IsFiniteMeasure μ]
    (hμ : ∀ a : ℂ,μ.map (PlanarVagueMeasure.translate a)=μ) (x : Lp ℝ 2 μ) :
    ∃ y : Lp ℝ 2 μ,(∀ a,crossoverStationaryTranslation μ hμ a y=y) ∧
      Tendsto (fun R ↦ (Real.pi*R^2)⁻¹ • ∫ a in Metric.closedBall (0:ℂ) R,
        crossoverStationaryTranslation μ hμ a x) atTop (𝓝 y) ∧ inner ℝ x y=‖y‖^2 :=
  tendsto_crossoverDiskTranslationAverage (crossoverStationaryTranslation μ hμ)
    (crossoverStationaryTranslation_norm_le hμ) (continuous_crossoverStationaryTranslation hμ)
    (crossoverStationaryTranslation_add hμ) x

end NHBandPoisson
