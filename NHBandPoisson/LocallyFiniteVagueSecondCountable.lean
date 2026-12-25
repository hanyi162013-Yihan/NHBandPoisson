module

public import NHBandPoisson.LocallyFiniteObservation
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UrysohnsLemma

/-! A countable family of compactly supported integrals generates the
vague topology on locally finite observations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Topology CompactlySupported ENNReal

namespace NHBandPoisson.LocallyFiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem tendsto_iff_testIntegral {I : Type*} {l : Filter I}
    {p : I→LocallyFiniteBorelObservation X} {q : LocallyFiniteBorelObservation X} :
    Tendsto p l (𝓝 q) ↔ ∀ f : C_c(X,ℝ),Tendsto (fun i ↦ testIntegral f (p i)) l (𝓝 (testIntegral f q)) := by
  refine ⟨fun h f ↦ (continuous_testIntegral f).continuousAt.tendsto.comp h,fun h ↦ ?_⟩
  apply isInducing_laplace.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro f
  apply tendsto_subtype_rng.mpr
  exact Real.continuous_exp.continuousAt.tendsto.comp (h f.val).neg

theorem abs_testIntegral_sub_le_uniformApprox [T2Space X] {K : Set X} (hK : IsCompact K)
    (p : LocallyFiniteBorelObservation X) (f g : C_c(X,ℝ))
    (hf : Function.support (f : X→ℝ)⊆K) (hg : Function.support (g : X→ℝ)⊆K)
    {ε : ℝ} (hNear : ∀ x∈K,|f x-g x|≤ε) :
    |testIntegral f p-testIntegral g p|≤ε*p.measure.real K := by
  rw [testIntegral,testIntegral,← integral_sub f.integrable g.integrable,← Real.norm_eq_abs]
  let G := K.indicator (fun _ : X ↦ ε)
  have hGi : Integrable G p.measure :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hInt := norm_integral_le_of_norm_le hGi
    (ae_of_all p.measure (fun x ↦ by
      change ‖f x-g x‖≤G x
      rw [Real.norm_eq_abs]
      by_cases hx : x∈K
      · rw [show G x=ε from indicator_of_mem hx _]
        exact hNear x hx
      · have hf₀ : f x=0 := by contrapose! hx; exact hf hx
        have hg₀ : g x=0 := by contrapose! hx; exact hg hx
        rw [show G x=0 from indicator_of_notMem hx _,hf₀,hg₀,sub_zero,abs_zero]))
  rw [show G = _ from rfl,integral_indicator hK.measurableSet,setIntegral_const,smul_eq_mul,mul_comm] at hInt
  exact hInt

section CountableTests

variable [T2Space X] [RegularSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]

private def restrictSupportedTest (K : Set X) :
    {f : C_c(X,ℝ) // Function.support (f : X→ℝ)⊆K}→C(K,ℝ) :=
  fun f ↦ f.val.toContinuousMap.comp ⟨Subtype.val,continuous_subtype_val⟩

private theorem exists_countable_supportedTests (K : Set X) (hK : IsCompact K) :
    ∃ S : Set (C_c(X,ℝ)),S.Countable ∧
      (∀ g∈S,Function.support (g : X→ℝ)⊆K) ∧
      ∀ f : C_c(X,ℝ),Function.support (f : X→ℝ)⊆K → ∀ ε>0,
        ∃ g∈S,∀ x∈K,|f x-g x|<ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R := Set.range (restrictSupportedTest K)
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense R
  let g (u : R) : {f : C_c(X,ℝ) // Function.support (f : X→ℝ)⊆K} := u.property.choose
  have hEq (u : R) : restrictSupportedTest K (g u)=u.val := u.property.choose_spec
  refine ⟨(fun u : R ↦ (g u).val) '' D,hD.image _,?_,?_⟩
  · rintro _ ⟨u,_,rfl⟩
    exact (g u).property
  · intro f hf ε hε
    let r : R := ⟨restrictSupportedTest K ⟨f,hf⟩,mem_range_self _⟩
    obtain ⟨u,hu,hNear⟩ := Metric.mem_closure_iff.mp (hDense r) ε hε
    refine ⟨(g u).val,⟨u,hu,rfl⟩,fun x hx ↦ ?_⟩
    have hDist := ContinuousMap.dist_apply_le_dist (f:=r.val) (g:=u.val) ⟨x,hx⟩
    rw [show dist r.val u.val=dist r u from rfl] at hDist
    have h := hDist.trans_lt hNear
    rw [← hEq u] at h
    exact h

private theorem exists_countable_vagueTests :
    ∃ S : Set (C_c(X,ℝ)),S.Countable ∧ ∀ (f : C_c(X,ℝ)),
      ∃ K : Set X,IsCompact K ∧ ∃ χ∈S,(∀ x,0≤χ x) ∧ (∀ x∈K,χ x=1) ∧
        Function.support (f : X→ℝ)⊆K ∧
        ∀ ε>0,∃ g∈S,Function.support (g : X→ℝ)⊆K ∧ ∀ x∈K,|f x-g x|<ε := by
  let K := CompactExhaustion.choice X
  choose D hD hSupp hApprox using fun n ↦ exists_countable_supportedTests (K n) (K.isCompact n)
  have hCut (n : ℕ) : ∃ χ : C_c(X,ℝ),(∀ x,0≤χ x) ∧ (∀ x∈K n,χ x=1) := by
    obtain ⟨f,hOne,_,hCompact,hRange⟩ := exists_continuous_one_zero_of_isCompact
      (K.isCompact n) isOpen_interior.isClosed_compl
        (disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
    exact ⟨⟨f,hCompact⟩,fun x ↦ (hRange x).1,fun x hx ↦ hOne hx⟩
  choose χ hχ₀ hχ₁ using hCut
  let S := (⋃ n,D n) ∪ Set.range χ
  refine ⟨S,(countable_iUnion hD).union (countable_range χ),fun f ↦ ?_⟩
  obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
  have hf : Function.support (f : X→ℝ)⊆K n := (subset_tsupport _).trans hn
  refine ⟨K n,K.isCompact n,χ n,Or.inr (mem_range_self n),hχ₀ n,hχ₁ n,hf,?_⟩
  intro ε hε
  obtain ⟨g,hg,hNear⟩ := hApprox n f hf ε hε
  exact ⟨g,Or.inl (mem_iUnion.mpr ⟨n,hg⟩),hSupp n g hg,hNear⟩

omit [RegularSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem measureReal_le_testIntegral_of_eq_one {K : Set X} (hK : IsCompact K)
    (p : LocallyFiniteBorelObservation X) (χ : C_c(X,ℝ))
    (hχ₀ : ∀ x,0≤χ x) (hχ₁ : ∀ x∈K,χ x=1) :
    p.measure.real K≤testIntegral χ p := by
  rw [← integral_indicator_one hK.measurableSet,testIntegral]
  apply integral_mono ((integrable_indicator_iff hK.measurableSet).mpr
    (integrableOn_const hK.measure_lt_top.ne)) χ.integrable
  intro x
  by_cases hx : x∈K
  · rw [indicator_of_mem hx,hχ₁ x hx]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact hχ₀ x

private theorem tendsto_of_countable_vagueTests {I : Type*} {l : Filter I}
    {p : I→LocallyFiniteBorelObservation X} {q : LocallyFiniteBorelObservation X}
    {S : Set (C_c(X,ℝ))}
    (hS : ∀ (f : C_c(X,ℝ)),
      ∃ K : Set X,IsCompact K ∧ ∃ χ∈S,(∀ x,0≤χ x) ∧ (∀ x∈K,χ x=1) ∧
        Function.support (f : X→ℝ)⊆K ∧
        ∀ ε>0,∃ g∈S,Function.support (g : X→ℝ)⊆K ∧ ∀ x∈K,|f x-g x|<ε)
    (h : ∀ f∈S,Tendsto (fun i ↦ testIntegral f (p i)) l (𝓝 (testIntegral f q))) :
    Tendsto p l (𝓝 q) := by
  apply tendsto_iff_testIntegral.mpr
  intro f
  obtain ⟨K,hK,χ,hχ,hχ₀,hχ₁,hf,hApprox⟩ := hS f
  let c := testIntegral χ q+1
  have hc : 0<c := by
    have : 0≤testIntegral χ q := integral_nonneg hχ₀
    unfold c
    linarith
  have hMass : ∀ᶠ i in l,(p i).measure.real K≤c := by
    have hc' : testIntegral χ q<c := by unfold c; linarith
    filter_upwards [(h χ hχ).eventually (gt_mem_nhds hc')] with i hi
    exact (measureReal_le_testIntegral_of_eq_one hK (p i) χ hχ₀ hχ₁).trans hi.le
  have hMassQ : q.measure.real K≤c :=
    (measureReal_le_testIntegral_of_eq_one hK q χ hχ₀ hχ₁).trans (by unfold c; linarith)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := (ε/3)/c
  have hη : 0<η := by unfold η; positivity
  have hηc : η*c=ε/3 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨g,hg,hSupp,hNear⟩ := hApprox η hη
  have hBound (p : LocallyFiniteBorelObservation X) : |testIntegral f p-testIntegral g p|≤η*p.measure.real K :=
    abs_testIntegral_sub_le_uniformApprox hK p f g hf hSupp (fun x hx ↦ (hNear x hx).le)
  have hClose := Metric.tendsto_nhds.mp (h g hg) (ε/3) (by positivity)
  filter_upwards [hMass,hClose] with i hi hNearG
  have hl : |testIntegral f (p i)-testIntegral g (p i)|≤ε/3 :=
    (hBound (p i)).trans ((mul_le_mul_of_nonneg_left hi hη.le).trans_eq hηc)
  have hr : |testIntegral g q-testIntegral f q|≤ε/3 := by
    rw [abs_sub_comm]
    exact (hBound q).trans ((mul_le_mul_of_nonneg_left hMassQ hη.le).trans_eq hηc)
  change dist (testIntegral g (p i)) (testIntegral g q)<ε/3 at hNearG
  rw [Real.dist_eq] at hNearG ⊢
  linarith only [hl,hr,hNearG,abs_sub_le (testIntegral f (p i)) (testIntegral g (p i)) (testIntegral f q),
    abs_sub_le (testIntegral g (p i)) (testIntegral g q) (testIntegral f q)]

private theorem exists_inducing_countable_vagueCoordinates :
    ∃ S : Set (C_c(X,ℝ)),S.Countable ∧
      IsInducing (fun (p : LocallyFiniteBorelObservation X) (f : S) ↦ testIntegral f.val p) := by
  obtain ⟨S,hCount,hS⟩ := exists_countable_vagueTests (X:=X)
  letI : Countable S := hCount.to_subtype
  let C (p : LocallyFiniteBorelObservation X) (f : S) := testIntegral f.val p
  have hC : Continuous C := continuous_pi (fun f ↦ continuous_testIntegral f.val)
  have hInd : IsInducing C := by
    apply isInducing_iff_nhds.mpr
    intro p
    refine le_antisymm (Filter.map_le_iff_le_comap.mp hC.continuousAt.tendsto) ?_
    have hT : Tendsto (fun q : LocallyFiniteBorelObservation X ↦ q) (comap C (𝓝 (C p))) (𝓝 p) := by
      apply tendsto_of_countable_vagueTests hS
      intro f hf
      have hMap : Tendsto C (comap C (𝓝 (C p))) (𝓝 (C p)) := tendsto_comap
      exact tendsto_pi_nhds.mp hMap (⟨f,hf⟩ : S)
    exact tendsto_id'.mp hT
  exact ⟨S,hCount,hInd⟩

theorem measurable_of_measurable_underlying_measure {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → LocallyFiniteBorelObservation X} (hF : Measurable (measure ∘ F)) : Measurable F := by
  obtain ⟨S,hCount,hInd⟩ := exists_inducing_countable_vagueCoordinates (X := X)
  letI : Countable S := hCount.to_subtype
  let C (p : LocallyFiniteBorelObservation X) (f : S) := testIntegral f.val p
  have hC : Measurable (C ∘ F) := by
    apply Measurable.of_eval
    intro f
    have hPos := (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp f.val.continuous.measurable)).comp hF
    have hNeg := (Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp f.val.continuous.measurable.neg)).comp hF
    convert hPos.ennreal_toReal.sub hNeg.ennreal_toReal using 1
    funext p
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part f.val.integrable
  apply Measurable.of_comap_le
  change (borel (LocallyFiniteBorelObservation X)).comap F ≤ _
  have he : borel (LocallyFiniteBorelObservation X) = (inferInstance : MeasurableSpace (S → ℝ)).comap C := by
    rw [hInd.eq_induced,borel_comap,← BorelSpace.measurable_eq (α := S → ℝ)]
  rw [he,MeasurableSpace.comap_comp]
  exact hC.comap_le

instance : SecondCountableTopology (LocallyFiniteBorelObservation X) := by
  obtain ⟨S,hCount,hInd⟩ := exists_inducing_countable_vagueCoordinates (X:=X)
  have : Countable S := hCount.to_subtype
  exact hInd.secondCountableTopology

instance : TopologicalSpace.PseudoMetrizableSpace (LocallyFiniteBorelObservation X) := by
  obtain ⟨S,hCount,hInd⟩ := exists_inducing_countable_vagueCoordinates (X:=X)
  have : Countable S := hCount.to_subtype
  exact hInd.pseudoMetrizableSpace

end CountableTests

end NHBandPoisson.LocallyFiniteBorelObservation
