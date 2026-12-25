module

public import NHBandPoisson.WeakConvergenceVaryingReadout
public import NHBandPoisson.CompactProbabilityMeasureTestComparison

/-! Jointly continuous readouts induce continuous transformations
of laws. Near a fixed input law, this continuity is uniform over
compact sets of the remaining parameters. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem continuous_probabilityMeasure_map_of_joint_continuous
    {A X Y : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {T : A × X → Y} (hT : Continuous T) :
    Continuous (fun q : A × ProbabilityMeasure X ↦ q.2.map (fun x ↦ T (q.1,x))) := by
  apply continuous_iff_seqContinuous.mpr
  intro p q hp
  let F (n : ℕ) (x : X) := T ((p n).1,x)
  let G (x : X) := T (q.1,x)
  have hP := continuous_snd.continuousAt.tendsto.comp hp
  have hA := continuous_fst.continuousAt.tendsto.comp hp
  have hF (n : ℕ) : Continuous (F n) := hT.comp (continuous_const.prodMk continuous_id)
  have hG : Continuous G := hT.comp (continuous_const.prodMk continuous_id)
  exact tendsto_probabilityMeasure_map_of_varying_readout hP F (fun n ↦ (hF n).measurable)
    G hG (fun _ hψ _ _ hf ↦ hT.continuousAt.tendsto.comp ((hA.comp hψ).prodMk_nhds hf))

set_option maxHeartbeats 9000000 in
theorem exists_uniform_probabilityMeasure_transform_lt_on_compact
    {A E X Y : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SeparableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]
    {T : A × (E × ProbabilityMeasure X) → ProbabilityMeasure Y} (hT : Continuous T)
    {K : Set A} (hK : IsCompact K) (e₀ : E) (P₀ : ProbabilityMeasure X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ U ∈ 𝓝 e₀, ∀ a ∈ K, ∀ e ∈ U, ∀ P : ProbabilityMeasure X,
      levyProkhorovDist (P : Measure X) (P₀ : Measure X) < δ →
      levyProkhorovDist (T (a,(e,P)) : Measure Y) (T (a,(e₀,P₀)) : Measure Y) < ε := by
  let Z := A × (E × ProbabilityMeasure X)
  let D (p : Z) := levyProkhorovDist (T p : Measure Y) (T (p.1,(e₀,P₀)) : Measure Y)
  let S := {p : Z | D p < ε}
  have hRepl : Continuous (fun p : Z ↦ (p.1,(e₀,P₀))) := continuous_fst.prodMk continuous_const
  have hD : Continuous D :=
    continuous_levyProkhorovDist_probabilityMeasure.comp (hT.prodMk (hT.comp hRepl))
  have hS : IsOpen S := isOpen_lt hD continuous_const
  let b := (e₀,P₀)
  have hBase : K ×ˢ {b} ⊆ S := by
    rintro ⟨f,x⟩ ⟨hf,hx⟩
    have he : x = b := hx
    subst x
    change levyProkhorovDist (T (f,b) : Measure Y) (T (f,b) : Measure Y) < ε
    rwa [levyProkhorovDist_self]
  obtain ⟨U,V,_,hV,hKU,hBV,hUV⟩ := generalized_tube_lemma hK isCompact_singleton hS hBase
  obtain ⟨A₀,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds (hBV (mem_singleton b)))
  let Q := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  have hPre : Q.symm ⁻¹' B ∈ 𝓝 (Q P₀) := by
    apply Q.symm.continuous.continuousAt.preimage_mem_nhds
    rwa [Homeomorph.symm_apply_apply]
  obtain ⟨δ,hδ,hSubset⟩ := Metric.mem_nhds_iff.mp hPre
  refine ⟨δ,hδ,A₀,hA,?_⟩
  intro f hf e he P hP
  have hPM : Q P ∈ Metric.ball (Q P₀) δ := hP
  have hPM' : P ∈ B := by
    have hh := hSubset hPM
    change Q.symm (Q P) ∈ B at hh
    rwa [Homeomorph.symm_apply_apply] at hh
  have hPair : (e,P) ∈ A₀ ×ˢ B := ⟨he,hPM'⟩
  have hFull : (f,(e,P)) ∈ U ×ˢ V := ⟨hKU hf,hAB hPair⟩
  exact hUV hFull

end NHBandPoisson
