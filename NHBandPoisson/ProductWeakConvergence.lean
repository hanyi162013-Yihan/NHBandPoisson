module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Metrizable.Uniformity

/-! Finite coordinate restrictions determine weak convergence to an
inner regular law on a countable product of metrizable spaces. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal

namespace NHBandPoisson

variable {I : Type*} {X : I → Type*} [∀ i,TopologicalSpace (X i)]

theorem exists_finset_openCylinder_between {K U : Set ((i : I) → X i)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) :
    ∃ (s : Finset I) (V : Set ((i : s) → X i.val)),
      IsOpen V ∧ K⊆s.restrict ⁻¹' V ∧ s.restrict ⁻¹' V⊆U := by
  classical
  have hN (x : K) := isOpen_pi_iff.mp hU x.val (hKU x.property)
  choose J u hu hSub using hN
  let C (x : K) := (J x : Set I).pi (u x)
  have hC (x : K) : IsOpen (C x) := isOpen_set_pi (J x).finite_toSet (fun i hi ↦ (hu x i hi).1)
  have hCover : K⊆⋃ x : K,C x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,fun i hi ↦ (hu ⟨x,hx⟩ i hi).2⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover C hC hCover
  let s := F.biUnion J
  have hs (x : F) : J x.val⊆s := Finset.subset_biUnion_of_mem J x.property
  let D (x : F) : Set ((i : s) → X i.val) :=
    (Finset.restrict₂ (hs x)) ⁻¹' (univ.pi fun i : J x.val ↦ u x.val i.val)
  have hD (x : F) : IsOpen (D x) := by
    exact (isOpen_set_pi (Set.toFinite (univ : Set ↥(J x.val))) fun i _ ↦ (hu x.val i.val i.property).1).preimage
      (Finset.continuous_restrict₂ (hs x))
  have hFactor (x : F) : s.restrict ⁻¹' D x = C x.val := by
    ext y
    constructor
    · intro hy i hi
      exact hy ⟨i,hi⟩ (mem_univ _)
    · intro hy i _
      exact hy i.val i.property
  let V := ⋃ x : F,D x
  have hV : IsOpen V := isOpen_iUnion hD
  have hEq : s.restrict ⁻¹' V = ⋃ x∈F,C x := by
    change s.restrict ⁻¹' (⋃ x : F,D x)=_
    rw [preimage_iUnion]
    simp only [hFactor,iUnion_subtype]
  refine ⟨s,V,hV,hEq.symm ▸ hF,?_⟩
  rw [hEq]
  exact iUnion₂_subset fun x _ ↦ hSub x

theorem tendsto_of_finsetRestriction_tendsto [Countable I]
    [∀ i,MeasurableSpace (X i)] [∀ i,BorelSpace (X i)] [∀ i,SecondCountableTopology (X i)]
    [∀ i,TopologicalSpace.MetrizableSpace (X i)] {μ : ProbabilityMeasure ((i : I) → X i)}
    {μs : ℕ → ProbabilityMeasure ((i : I) → X i)}
    (hμ : (μ : Measure ((i : I) → X i)).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ s : Finset I,Tendsto (fun n ↦ (μs n).map s.restrict) atTop (𝓝 (μ.map s.restrict))) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro U hU
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨K,hKU,hK,haK⟩ := hμ hU a ha
  obtain ⟨s,V,hV,hKV,hVU⟩ := exists_finset_openCylinder_between hK hU hKU
  let : MetricSpace ((i : s) → X i.val) := TopologicalSpace.metrizableSpaceMetric _
  have hP := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h s) hV
  have hs : Measurable (s.restrict (π:=X)) := s.continuous_restrict.measurable
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply hs hV.measurableSet] at hP
  refine (haK.trans_le ((measure_mono hKV).trans hP)).trans_le ?_
  exact liminf_le_liminf (Eventually.of_forall fun n ↦ measure_mono (μ:=(μs n : Measure _)) hVU)

end NHBandPoisson
