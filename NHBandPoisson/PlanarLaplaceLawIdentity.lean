module

public import NHBandPoisson.PlanarLaplaceConvergence
public import NHBandPoisson.PlanarVaguePortmanteau
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Equality of laws from their Laplace functionals, and addition
of finitely many locally finite counting measures. -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators CompactlySupported

namespace NHBandPoisson.PlanarVagueMeasure

theorem probabilityMeasure_eq_of_laplace_of_innerRegular
    {μ ν : ProbabilityMeasure PlanarVagueMeasure}
    (hμ : (μ:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen)
    (hν : (ν:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : PlanarLaplaceTest,
      (∫ p,(laplace p f:ℝ) ∂μ)=(∫ p,(laplace p f:ℝ) ∂ν)) :
    μ=ν := by
  have hμν : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) := by
    apply tendsto_of_laplace hν
    intro f
    rw [← h f]
    exact tendsto_const_nhds
  have hνμ : Tendsto (fun _ : ℕ ↦ ν) atTop (𝓝 μ) := by
    apply tendsto_of_laplace hμ
    intro f
    rw [h f]
    exact tendsto_const_nhds
  let C : Set (Set PlanarVagueMeasure) := {U | IsOpen U}
  have hC : IsPiSystem C := by
    intro U hU V hV _
    change IsOpen U at hU
    change IsOpen V at hV
    change IsOpen (U∩V)
    exact hU.inter hV
  have hTop : univ∈C := by
    change IsOpen (univ : Set PlanarVagueMeasure)
    exact isOpen_univ
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ ↦ univ) rfl hC
    (iUnion_const univ) (fun _ ↦ hTop) (fun _ ↦ measure_ne_top _ _) ?_
  intro U hU
  change IsOpen U at hU
  have h₁ := le_liminf_measure_open_of_weak_tendsto hν hμν hU
  have h₂ := le_liminf_measure_open_of_weak_tendsto hμ hνμ hU
  rw [liminf_const] at h₁ h₂
  exact le_antisymm h₂ h₁

theorem innerRegular_map_continuous {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω→PlanarVagueMeasure} (hF : Continuous F) :
    (μ.map F).InnerRegularWRT IsCompact IsOpen := by
  let : T2Space PlanarVagueMeasure :=
    (show IsEmbedding laplace from ⟨isInducing_laplace,injective_laplace⟩).t2Space
  intro U hU r hr
  rw [Measure.map_apply hF.measurable hU.measurableSet] at hr
  obtain ⟨K,hKU,hK,hrK⟩ := innerRegular_isCompact_isClosed_measurableSet_of_finite μ
    (hU.preimage hF).measurableSet r hr
  have hCompact : IsCompact (F '' K) := hK.1.image hF
  refine ⟨F '' K,Set.image_subset_iff.mpr hKU,hCompact,?_⟩
  rw [Measure.map_apply hF.measurable hCompact.isClosed.measurableSet]
  exact hrK.trans_le (measure_mono (Set.subset_preimage_image _ _))

theorem ext_measure {p q : PlanarVagueMeasure} (h : p.measure=q.measure) : p=q := by
  cases p
  cases q
  cases h
  rfl

noncomputable def empty : PlanarVagueMeasure := ⟨0,inferInstance⟩

noncomputable def single (z : ℂ) : PlanarVagueMeasure := ⟨Measure.dirac z,inferInstance⟩

private theorem measure_ball_one_lt_top (p : PlanarVagueMeasure) (z : ℂ) :
    p.measure (Metric.ball z 1)<∞ :=
  (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall z 1).measure_lt_top

noncomputable def finiteSum {I : Type*} [Fintype I] (p : I→PlanarVagueMeasure) : PlanarVagueMeasure where
  measure := ∑ i,(p i).measure
  locallyFinite := by
    constructor
    intro z
    refine ⟨Metric.ball z 1,Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),?_⟩
    rw [Measure.finsetSum_apply _ _ _]
    exact (ENNReal.sum_ne_top.mpr (fun i _ ↦ (measure_ball_one_lt_top (p i) z).ne)).lt_top

noncomputable def add (p q : PlanarVagueMeasure) : PlanarVagueMeasure where
  measure := p.measure+q.measure
  locallyFinite := by
    constructor
    intro z
    refine ⟨Metric.ball z 1,Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),?_⟩
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨measure_ball_one_lt_top p z,measure_ball_one_lt_top q z⟩

theorem continuous_single : Continuous single := by
  apply continuous_iff_testIntegral.mpr
  intro f
  change Continuous (fun z ↦ ∫ w,f w ∂Measure.dirac z)
  simp_rw [integral_dirac]
  exact f.continuous

theorem add_empty (p : PlanarVagueMeasure) : add p empty=p :=
  ext_measure (add_zero _)

theorem empty_add (p : PlanarVagueMeasure) : add empty p=p :=
  ext_measure (zero_add _)

theorem testIntegral_finiteSum {I : Type*} [Fintype I] (p : I→PlanarVagueMeasure) (f : C_c(ℂ,ℝ)) :
    testIntegral f (finiteSum p)=∑ i,testIntegral f (p i) := by
  unfold testIntegral finiteSum
  apply integral_finsetSum_measure
  exact fun _ _ ↦ f.integrable

theorem testIntegral_add (p q : PlanarVagueMeasure) (f : C_c(ℂ,ℝ)) :
    testIntegral f (add p q)=testIntegral f p+testIntegral f q :=
  integral_add_measure f.integrable f.integrable

theorem continuous_finiteSum {I : Type*} [Fintype I] : Continuous (finiteSum (I:=I)) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  change Continuous (fun p : I→PlanarVagueMeasure ↦ testIntegral f (finiteSum p))
  simp_rw [testIntegral_finiteSum]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_testIntegral f).comp (continuous_apply i)

theorem continuous_add : Continuous (fun p : PlanarVagueMeasure×PlanarVagueMeasure ↦ add p.1 p.2) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  change Continuous (fun p : PlanarVagueMeasure×PlanarVagueMeasure ↦ testIntegral f (add p.1 p.2))
  simp_rw [testIntegral_add]
  exact ((continuous_testIntegral f).comp continuous_fst).add
    ((continuous_testIntegral f).comp continuous_snd)

theorem laplace_finiteSum {I : Type*} [Fintype I] (p : I→PlanarVagueMeasure)
    (f : PlanarLaplaceTest) :
    (laplace (finiteSum p) f:ℝ)=∏ i,(laplace (p i) f:ℝ) := by
  change Real.exp (-testIntegral f.val (finiteSum p))=∏ i,Real.exp (-testIntegral f.val (p i))
  rw [testIntegral_finiteSum,← Finset.sum_neg_distrib,Real.exp_sum]

theorem laplace_add_measure (p q : PlanarVagueMeasure) (f : PlanarLaplaceTest) :
    (laplace (add p q) f:ℝ)=(laplace p f:ℝ)*(laplace q f:ℝ) := by
  change Real.exp (-testIntegral f.val (add p q))=
    Real.exp (-testIntegral f.val p)*Real.exp (-testIntegral f.val q)
  rw [testIntegral_add,neg_add,Real.exp_add]

end NHBandPoisson.PlanarVagueMeasure
