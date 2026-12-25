module

public import NHBandPoisson.PoissonObservationCellLength

/-! A fixed observation site splits its size-biased switch cell at an
independent uniform fraction. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchWaitPair (a : ℝ) (p : State) : ℝ≥0∞ × ℝ≥0∞ :=
  (backwardSwitchWait a p,forwardSwitchWait a p)

theorem measurable_poissonSwitchWaitPair (a : ℝ) : Measurable (poissonSwitchWaitPair a) :=
  (measurable_backwardSwitchWait a).prodMk (measurable_forwardSwitchWait a)

def poissonSwitchWaitLaw (a : ℝ) : Measure (ℝ≥0∞ × ℝ≥0∞) :=
  law.map (poissonSwitchWaitPair a)

instance (a : ℝ) : IsProbabilityMeasure (poissonSwitchWaitLaw a) :=
  ⟨by rw [poissonSwitchWaitLaw,Measure.map_apply (measurable_poissonSwitchWaitPair a)
    MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem measure_poissonSwitchWaitLaw_survival (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    poissonSwitchWaitLaw a (Ici (ENNReal.ofReal s) ×ˢ Ici (ENNReal.ofReal t)) =
      ENNReal.ofReal (nearestAtomDistanceProbability (s+t)) := by
  rw [poissonSwitchWaitLaw,Measure.map_apply (measurable_poissonSwitchWaitPair a)
    (measurableSet_Ici.prod measurableSet_Ici)]
  change law {p | ENNReal.ofReal s ≤ backwardSwitchWait a p ∧
    ENNReal.ofReal t ≤ forwardSwitchWait a p} = _
  rw [← ofReal_measureReal,real_law_backward_forwardSwitchWait_survival a hs ht]

private theorem measure_eq_on_Ici_rectangles
    {μ ν : Measure (ℝ≥0∞ × ℝ≥0∞)} [IsFiniteMeasure μ]
    (h : ∀ u v : ℝ≥0∞, μ (Ici u ×ˢ Ici v) = ν (Ici u ×ˢ Ici v)) : μ = ν := by
  let C := range (Ici : ℝ≥0∞ → Set ℝ≥0∞)
  have hUniv : univ ∈ C := ⟨0,Ici_bot⟩
  have hSpan : IsCountablySpanning C := ⟨fun _ ↦ univ,fun _ ↦ hUniv,iUnion_const univ⟩
  have hC : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ≥0∞) := by
    have hBorel : (inferInstance : MeasurableSpace ℝ≥0∞) = borel ℝ≥0∞ :=
      BorelSpace.measurable_eq
    exact (borel_eq_generateFrom_Ici ℝ≥0∞).symm.trans hBorel.symm
  have hGen := generateFrom_eq_prod hC hC hSpan hSpan
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ ↦ univ) hGen.symm
    (isPiSystem_Ici.prod isPiSystem_Ici) (iUnion_const univ) ?_ (fun _ ↦ measure_ne_top _ _) ?_
  · intro n
    exact ⟨univ,hUniv,univ,hUniv,univ_prod_univ⟩
  · rintro _ ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    exact h u v

theorem poissonSwitchWaitLaw_eq_splitPoissonObservationCellLaw (a : ℝ) :
    poissonSwitchWaitLaw a = splitPoissonObservationCellLaw := by
  apply measure_eq_on_Ici_rectangles
  intro u v
  by_cases h : u = ∞ ∨ v = ∞
  · have hCheck {x y : ℝ≥0∞} (hx : x < ∞) (hy : y < ∞) :
        ¬(u ≤ x ∧ v ≤ y) := by
      intro hp
      rcases h with hU | hV
      · exact hx.not_ge (hU ▸ hp.1)
      · exact hy.not_ge (hV ▸ hp.2)
    have h1 : poissonSwitchWaitLaw a (Ici u ×ˢ Ici v) = 0 := by
      rw [poissonSwitchWaitLaw,Measure.map_apply (measurable_poissonSwitchWaitPair a)
        (measurableSet_Ici.prod measurableSet_Ici),← measure_empty (μ := law)]
      apply measure_congr
      filter_upwards [ae_backwardSwitchWait_lt_top a,ae_forwardSwitchWait_lt_top a] with p hp hq
      exact propext (iff_false_intro (hCheck hp hq))
    have h2 : splitPoissonObservationCellLaw (Ici u ×ˢ Ici v) = 0 := by
      rw [splitPoissonObservationCellLaw,Measure.map_apply measurable_splitPoissonObservationCell
        (measurableSet_Ici.prod measurableSet_Ici)]
      have hEmpty : splitPoissonObservationCell ⁻¹' (Ici u ×ˢ Ici v) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p
        exact hCheck ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      rw [hEmpty,measure_empty]
    exact h1.trans h2.symm
  · push Not at h
    rw [← ENNReal.ofReal_toReal h.1,← ENNReal.ofReal_toReal h.2,
      measure_poissonSwitchWaitLaw_survival a ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      measure_splitPoissonObservationCellLaw_survival ENNReal.toReal_nonneg ENNReal.toReal_nonneg]

def observationCellLengthFraction (p : ℝ≥0∞ × ℝ≥0∞) : ℝ≥0∞ × ℝ :=
  (p.1+p.2,p.1.toReal/(p.1+p.2).toReal)

theorem measurable_observationCellLengthFraction : Measurable observationCellLengthFraction := by
  have hAdd : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1+p.2) := measurable_fst.add measurable_snd
  exact hAdd.prodMk ((ENNReal.measurable_toReal.comp measurable_fst).div (ENNReal.measurable_toReal.comp hAdd))

theorem map_poissonSwitchWaitLaw_observationCellLengthFraction (a : ℝ) :
    (poissonSwitchWaitLaw a).map observationCellLengthFraction =
      poissonObservationCellLengthLaw.prod openUnitUniform := by
  rw [poissonSwitchWaitLaw_eq_splitPoissonObservationCellLaw,splitPoissonObservationCellLaw,
    Measure.map_map measurable_observationCellLengthFraction measurable_splitPoissonObservationCell]
  have h : observationCellLengthFraction ∘ splitPoissonObservationCell
      =ᵐ[poissonObservationCellLengthLaw.prod openUnitUniform] id := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_observationCellLengthFraction.comp measurable_splitPoissonObservationCell)
      measurable_id)).mpr
    filter_upwards [ae_poissonObservationCellLengthLaw_pos_lt_top] with g hg
    filter_upwards [ae_mem_openUnitUniform] with u hu
    have hG : 0 < g.toReal := ENNReal.toReal_pos hg.1.ne' hg.2.ne
    have hL : 0 ≤ u*g.toReal := mul_nonneg hu.1.le hG.le
    have hR : 0 ≤ (1-u)*g.toReal := mul_nonneg (sub_nonneg.mpr hu.2.le) hG.le
    have hSum : ENNReal.ofReal (u*g.toReal) + ENNReal.ofReal ((1-u)*g.toReal) = g := by
      rw [← ENNReal.ofReal_add hL hR]
      rw [show u*g.toReal+(1-u)*g.toReal = g.toReal by ring,ENNReal.ofReal_toReal hg.2.ne]
    change (ENNReal.ofReal (u*g.toReal) + ENNReal.ofReal ((1-u)*g.toReal),
      (ENNReal.ofReal (u*g.toReal)).toReal /
        (ENNReal.ofReal (u*g.toReal) + ENNReal.ofReal ((1-u)*g.toReal)).toReal) = (g,u)
    rw [hSum,ENNReal.toReal_ofReal hL,mul_div_cancel_right₀ _ hG.ne']
  rw [Measure.map_congr h,Measure.map_id]

end NHBandPoisson.PlanarPoissonSample
