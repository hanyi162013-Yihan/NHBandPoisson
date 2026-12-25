module

public import NHBandPoisson.PlanarVagueMeasurableRestriction

/-! Vague measures and their families embed measurably into the
underlying spaces of Borel measures. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace NHBandPoisson.PlanarVagueMeasure

theorem measurableSet_isLocallyFinitePlanarMeasure :
    MeasurableSet {μ : Measure ℂ | IsLocallyFiniteMeasure μ} := by
  have he : {μ : Measure ℂ | IsLocallyFiniteMeasure μ} =
      ⋂ n : ℕ,{μ : Measure ℂ | μ (closedBall (0:ℂ) (n:ℝ))<∞} := by
    ext μ
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h n
      exact (isCompact_closedBall _ _).measure_lt_top
    · intro h
      constructor
      intro x
      obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖+1)
      refine ⟨ball x 1,ball_mem_nhds _ zero_lt_one,?_⟩
      refine (measure_mono ?_).trans_lt (h n)
      intro z hz
      change dist z 0≤(n:ℝ)
      have h1 : dist z x<1 := hz
      have h2 := dist_triangle z x (0:ℂ)
      rw [dist_zero_right x] at h2
      linarith only [h1,h2,hn]
  rw [he]
  exact MeasurableSet.iInter (fun n ↦ measurableSet_lt (Measure.measurable_coe measurableSet_closedBall)
    measurable_const)

def equivLocallyFiniteMeasures : PlanarVagueMeasure ≃ᵐ {μ : Measure ℂ // IsLocallyFiniteMeasure μ} where
  toFun p := ⟨p.measure,p.locallyFinite⟩
  invFun μ := ⟨μ.val,μ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_measure.subtype_mk
  measurable_invFun := measurable_of_measurable_measure measurable_subtype_coe

theorem measurableEmbedding_measure : MeasurableEmbedding measure :=
  (MeasurableEmbedding.subtype_coe measurableSet_isLocallyFinitePlanarMeasure).comp
    equivLocallyFiniteMeasures.measurableEmbedding

def equivLocallyFiniteMeasureFamily (I : Type*) :
    (I→PlanarVagueMeasure) ≃ᵐ {μ : I→Measure ℂ // ∀ i,IsLocallyFiniteMeasure (μ i)} where
  toFun p := ⟨fun i ↦ (p i).measure,fun i ↦ (p i).locallyFinite⟩
  invFun μ i := ⟨μ.val i,μ.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (Measurable.of_eval fun i ↦ measurable_measure.comp (measurable_pi_apply i)).subtype_mk
  measurable_invFun := Measurable.of_eval fun i ↦ measurable_of_measurable_measure
    ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem measurableEmbedding_measureFamily (I : Type*) [Countable I] :
    MeasurableEmbedding (fun p : I→PlanarVagueMeasure ↦ fun i ↦ (p i).measure) := by
  have hSet : MeasurableSet {μ : I→Measure ℂ | ∀ i,IsLocallyFiniteMeasure (μ i)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i measurableSet_isLocallyFinitePlanarMeasure
  exact (MeasurableEmbedding.subtype_coe hSet).comp (equivLocallyFiniteMeasureFamily I).measurableEmbedding

end NHBandPoisson.PlanarVagueMeasure
