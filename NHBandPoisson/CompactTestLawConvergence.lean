module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma

/-! A multiplicative family of tests on a compact embedding determines
weak convergence to a law that is inner regular on open sets. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal

namespace NHBandPoisson

variable {X K : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace K] [CompactSpace K] [T2Space K]

private theorem integrable_compactEmbedding_test (μ : ProbabilityMeasure X) {e : X → K} (he : Continuous e)
    (f : C(K,ℝ)) : Integrable (fun p ↦ f (e p)) μ :=
  Integrable.of_bound (f.continuous.comp he).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x ↦ f.norm_coe_le_norm (e x))

theorem abs_integral_compactEmbedding_sub_le (μ : ProbabilityMeasure X) {e : X → K} (he : Continuous e)
    (f g : C(K,ℝ)) :
    |(∫ p,f (e p) ∂μ)-(∫ p,g (e p) ∂μ)|≤‖f-g‖ := by
  rw [← integral_sub (integrable_compactEmbedding_test μ he f) (integrable_compactEmbedding_test μ he g),
    ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (integrable_compactEmbedding_test μ he (f-g)).norm (integrable_const ‖f-g‖)
    (fun p ↦ (f-g).norm_coe_le_norm _)).trans_eq ?_
  simp

theorem le_liminf_measure_open_of_compactEmbedding_integrals
    {J : Type*} {l : Filter J} {μ : ProbabilityMeasure X} {μs : J → ProbabilityMeasure X}
    {e : X → K} (he : IsEmbedding e)
    (hμ : (μ : Measure X).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : C(K,ℝ),Tendsto (fun n ↦ ∫ p,f (e p) ∂μs n) l (𝓝 (∫ p,f (e p) ∂μ)))
    {U : Set X} (hU : IsOpen U) :
    (μ:Measure X) U≤l.liminf (fun n ↦ (μs n:Measure X) U) := by
  let hC := he.continuous
  let : T2Space X := he.t2Space
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨S,hSU,hS,hrS⟩ := hμ hU r hr
  obtain ⟨V,hV,rfl⟩ := he.isInducing.isOpen_iff.mp hU
  have hE : IsClosed (e '' S) := (hS.image hC).isClosed
  have hDis : Disjoint Vᶜ (e '' S) := disjoint_left.mpr fun _ hv ⟨p,hp,hep⟩ ↦ hv (hep ▸ hSU hp)
  obtain ⟨f,hf₀,hf₁,hfb⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hE hDis
  let g (p : X) := ENNReal.ofReal (f (e p))
  have hInt (ν : ProbabilityMeasure X) : (∫⁻ p,g p ∂ν)=ENNReal.ofReal (∫ p,f (e p) ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_compactEmbedding_test ν hC f)
      (Eventually.of_forall fun p ↦ (hfb _).1)).symm
  have hSle : (μ : Measure X) S≤∫⁻ p,g p ∂μ := by
    rw [← lintegral_indicator_one hS.isClosed.measurableSet]
    apply lintegral_mono
    intro p
    by_cases hp : p∈S
    · rw [indicator_of_mem hp]
      change 1≤ENNReal.ofReal (f (e p))
      rw [show f (e p)=1 from hf₁ (mem_image_of_mem _ hp),ENNReal.ofReal_one]
    · rw [indicator_of_notMem hp]
      exact zero_le
  have hUle (n : J) : (∫⁻ p,g p ∂μs n)≤(μs n : Measure X) (e ⁻¹' V) := by
    rw [← lintegral_indicator_one (hV.preimage hC).measurableSet]
    apply lintegral_mono
    intro p
    by_cases hp : e p∈V
    · rw [indicator_of_mem (show p∈e ⁻¹' V from hp),Pi.one_apply,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hfb _).2
    · rw [indicator_of_notMem (show p∉e ⁻¹' V from hp)]
      simp [g,show f (e p)=0 from hf₀ hp]
  have hT : Tendsto (fun n ↦ ∫⁻ p,g p ∂μs n) l (𝓝 (∫⁻ p,g p ∂μ)) := by
    simp_rw [hInt]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h f)
  obtain ⟨t,hrt,htS⟩ := exists_between hrS
  refine hrt.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [(tendsto_order.mp hT).1 t (htS.trans_le hSle)] with n hn
  exact hn.le.trans (hUle n)

theorem tendsto_of_compactEmbedding_integrals {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    {e : X → K} (he : IsEmbedding e)
    (hμ : (μ : Measure X).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : C(K,ℝ),Tendsto (fun n ↦ ∫ p,f (e p) ∂μs n) atTop (𝓝 (∫ p,f (e p) ∂μ))) :
    Tendsto μs atTop (𝓝 μ) := by
  exact tendsto_of_forall_isOpen_le_liminf_nat' (fun _ hU ↦
    le_liminf_measure_open_of_compactEmbedding_integrals he hμ h hU)

theorem le_liminf_measure_open_of_compactEmbedding_weak
    {J : Type*} {l : Filter J} {μ : ProbabilityMeasure X} {μs : J → ProbabilityMeasure X}
    {e : X → K} (he : IsEmbedding e)
    (hμ : (μ : Measure X).InnerRegularWRT IsCompact IsOpen) (h : Tendsto μs l (𝓝 μ))
    {U : Set X} (hU : IsOpen U) :
    (μ:Measure X) U≤l.liminf (fun n ↦ (μs n:Measure X) U) := by
  apply le_liminf_measure_open_of_compactEmbedding_integrals he hμ _ hU
  intro f
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    ((BoundedContinuousFunction.mkOfCompact f).compContinuous ⟨e,he.continuous⟩)

theorem tendsto_of_compactEmbedding_testMonoid {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    {e : X → K} (he : IsEmbedding e)
    (hμ : (μ : Measure X).InnerRegularWRT IsCompact IsOpen)
    (tests : Submonoid C(K,ℝ)) (hSep : (Algebra.adjoin ℝ (tests:Set C(K,ℝ))).SeparatesPoints)
    (h : ∀ f ∈ tests,Tendsto (fun n ↦ ∫ p,f (e p) ∂μs n) atTop (𝓝 (∫ p,f (e p) ∂μ))) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_compactEmbedding_integrals he hμ
  intro f
  let A := Algebra.adjoin ℝ (tests:Set C(K,ℝ))
  let hC := he.continuous
  have hSpan (g : C(K,ℝ)) (hg : g∈A) :
      Tendsto (fun n ↦ ∫ p,g (e p) ∂μs n) atTop (𝓝 (∫ p,g (e p) ∂μ)) := by
    change g∈A.toSubmodule at hg
    rw [show A.toSubmodule=Submodule.span ℝ (tests:Set C(K,ℝ)) by
      unfold A
      rw [Algebra.adjoin_eq_span,Submonoid.closure_eq]] at hg
    induction hg using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => simp
    | add a b ha hb h₁ h₂ =>
      have hAdd (ν : ProbabilityMeasure X) :
          (∫ p,(a+b) (e p) ∂ν)=(∫ p,a (e p) ∂ν)+∫ p,b (e p) ∂ν :=
        integral_add (integrable_compactEmbedding_test ν hC a) (integrable_compactEmbedding_test ν hC b)
      simp_rw [hAdd]
      exact h₁.add h₂
    | smul r a ha h₁ =>
      have hMul (ν : ProbabilityMeasure X) : (∫ p,(r • a) (e p) ∂ν)=r*(∫ p,a (e p) ∂ν) :=
        integral_const_mul _ _
      simp_rw [hMul]
      exact h₁.const_mul _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨⟨g,hg⟩,hfg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    A hSep f (ε/3) (by positivity)
  change ‖g-f‖<ε/3 at hfg
  filter_upwards [(Metric.tendsto_nhds.mp (hSpan g hg)) (ε/3) (by positivity)] with n hn
  have h₁ := abs_integral_compactEmbedding_sub_le (μs n) hC f g
  have h₂ := abs_integral_compactEmbedding_sub_le μ hC g f
  rw [Real.dist_eq] at hn ⊢
  rw [norm_sub_rev] at h₁
  exact ((abs_sub_le _ (∫ p,g (e p) ∂μs n) _).trans
    (add_le_add le_rfl (abs_sub_le _ (∫ p,g (e p) ∂μ) _))).trans_lt (by linarith only [h₁,h₂,hfg,hn])

end NHBandPoisson
