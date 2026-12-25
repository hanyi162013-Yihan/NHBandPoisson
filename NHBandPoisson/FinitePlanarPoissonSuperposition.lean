module

public import NHBandPoisson.FinitePlanarPoissonLaw

/-! Independent finite Poisson processes superpose to the process
whose intensity is the sum of their intensities. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators CompactlySupported

namespace NHBandPoisson.FinitePlanarPoisson

open PlanarVagueMeasure

private theorem continuous_laplace_eval (f : PlanarLaplaceTest) :
    Continuous (fun p : PlanarVagueMeasure ↦ (laplace p f:ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)

private theorem integrable_linearized_laplace (σ : Measure ℂ) [IsFiniteMeasure σ]
    (f : PlanarLaplaceTest) : Integrable (fun z ↦ 1-Real.exp (-f.val z)) σ := by
  have hg : Continuous (fun z ↦ 1-Real.exp (-f.val z)) :=
    continuous_const.sub (Real.continuous_exp.comp f.val.continuous.neg)
  apply Integrable.of_bound hg.aestronglyMeasurable 1
  apply ae_of_all
  intro z
  have h₀ : 0≤1-Real.exp (-f.val z) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property z)))
  rw [Real.norm_of_nonneg h₀]
  exact sub_le_self _ (Real.exp_nonneg _)

theorem measurePreserving_state_configuration (σ : Measure ℂ) [IsFiniteMeasure σ] :
    MeasurePreserving configuration (stateLaw σ) (law σ:Measure PlanarVagueMeasure) :=
  ⟨continuous_configuration.measurable,rfl⟩

theorem integral_state_configuration_laplace (σ : Measure ℂ) [IsFiniteMeasure σ]
    (f : PlanarLaplaceTest) :
    (∫ x,(laplace (configuration x) f:ℝ) ∂stateLaw σ)=∫ p,(laplace p f:ℝ) ∂law σ := by
  change _=∫ p,(laplace p f:ℝ) ∂(stateLaw σ).map configuration
  rw [integral_map continuous_configuration.measurable.aemeasurable
    (continuous_laplace_eval f).aestronglyMeasurable]

set_option maxHeartbeats 1300000 in
theorem law_finsetSum_eq_map_state_finiteSum {I : Type*} [Fintype I]
    (σ : I→Measure ℂ) [∀ i,IsFiniteMeasure (σ i)] :
    (law (∑ i,σ i):Measure PlanarVagueMeasure)=
      (Measure.pi (fun i ↦ stateLaw (σ i))).map
        (fun p : I→State ↦ finiteSum (fun i ↦ configuration (p i))) := by
  let μ := Measure.pi (fun i ↦ stateLaw (σ i))
  let F (p : I→State) := finiteSum (fun i ↦ configuration (p i))
  have hF : Continuous F := continuous_finiteSum.comp
    (continuous_pi fun i ↦ continuous_configuration.comp (continuous_apply i))
  let ν : ProbabilityMeasure PlanarVagueMeasure :=
    ⟨μ.map F,(Measure.isProbabilityMeasure_map_iff hF.measurable.aemeasurable).mpr inferInstance⟩
  have hν : (ν:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen :=
    innerRegular_map_continuous μ hF
  have he : law (∑ i,σ i)=ν := by
    apply probabilityMeasure_eq_of_laplace_of_innerRegular (law_innerRegular _) hν
    intro f
    rw [integral_law_laplace]
    change _=(∫ p,(laplace p f:ℝ) ∂μ.map F)
    rw [integral_map hF.measurable.aemeasurable (continuous_laplace_eval f).aestronglyMeasurable]
    have hP (p : I→State) : (laplace (F p) f:ℝ)=∏ i,(laplace (configuration (p i)) f:ℝ) :=
      laplace_finiteSum _ f
    simp_rw [hP]
    have hProd := integral_fintype_prod_eq_prod (μ:=fun i ↦ stateLaw (σ i))
      (fun _ x ↦ (laplace (configuration x) f:ℝ))
    rw [show (∫ p,∏ i,(laplace (configuration (p i)) f:ℝ) ∂μ)=
      ∏ i,∫ x,(laplace (configuration x) f:ℝ) ∂stateLaw (σ i) from hProd]
    simp_rw [integral_state_configuration_laplace,integral_law_laplace,← Real.exp_sum,Finset.sum_neg_distrib]
    congr 1
    rw [integral_finsetSum_measure (fun i _ ↦ integrable_linearized_laplace (σ i) f)]
  exact congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P:Measure PlanarVagueMeasure)) he

set_option maxHeartbeats 1300000 in
theorem law_add_eq_map_state_add (σ τ : Measure ℂ) [IsFiniteMeasure σ] [IsFiniteMeasure τ] :
    (law (σ+τ):Measure PlanarVagueMeasure)=
      ((stateLaw σ).prod (stateLaw τ)).map
        (fun p : State×State ↦ add (configuration p.1) (configuration p.2)) := by
  let μ := (stateLaw σ).prod (stateLaw τ)
  let A (p : State×State) := add (configuration p.1) (configuration p.2)
  have hA : Continuous A := continuous_add.comp
    ((continuous_configuration.comp continuous_fst).prodMk (continuous_configuration.comp continuous_snd))
  let ν : ProbabilityMeasure PlanarVagueMeasure :=
    ⟨μ.map A,(Measure.isProbabilityMeasure_map_iff hA.measurable.aemeasurable).mpr inferInstance⟩
  have hν : (ν:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen :=
    innerRegular_map_continuous μ hA
  have he : law (σ+τ)=ν := by
    apply probabilityMeasure_eq_of_laplace_of_innerRegular (law_innerRegular _) hν
    intro f
    rw [integral_law_laplace]
    change _=(∫ p,(laplace p f:ℝ) ∂μ.map A)
    rw [integral_map hA.measurable.aemeasurable (continuous_laplace_eval f).aestronglyMeasurable]
    have ha (p : State×State) : (laplace (A p) f:ℝ)=
        (laplace (configuration p.1) f:ℝ)*(laplace (configuration p.2) f:ℝ) :=
      laplace_add_measure _ _ f
    simp_rw [ha]
    unfold μ
    rw [integral_prod_mul (μ:=stateLaw σ) (ν:=stateLaw τ)
          (fun p : State ↦ (laplace (configuration p) f:ℝ)) (fun p : State ↦ (laplace (configuration p) f:ℝ)),
      integral_state_configuration_laplace,integral_state_configuration_laplace,
      integral_law_laplace,integral_law_laplace,← Real.exp_add,
      integral_add_measure (integrable_linearized_laplace σ f) (integrable_linearized_laplace τ f),neg_add]
  exact congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P:Measure PlanarVagueMeasure)) he

end NHBandPoisson.FinitePlanarPoisson
