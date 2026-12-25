module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Finite unions of the members of a countable basis determine
weak convergence of probabilities and of finite measures of converging mass. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

def countableBasisUnion (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]
    (U : Finset (countableBasis X)) : Set X :=
  ⋃ u ∈ U, (u : Set X)

theorem isOpen_countableBasisUnion {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U : Finset (countableBasis X)) : IsOpen (countableBasisUnion X U) :=
  isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ isOpen_of_mem_countableBasis u.property

theorem tendsto_probabilityMeasure_of_basisUnions {X I : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {μ : ProbabilityMeasure X} {ν : I → ProbabilityMeasure X}
    (h : ∀ U : Finset (countableBasis X),
      Tendsto (fun i ↦ (ν i : Measure X) (countableBasisUnion X U)) l
        (𝓝 ((μ : Measure X) (countableBasisUnion X U)))) :
    Tendsto ν l (𝓝 μ) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  let J := {u : countableBasis X // (u : Set X) ⊆ G}
  let V (Q : Finset J) := ⋃ j ∈ Q, ((j.1 : countableBasis X) : Set X)
  have hSub (Q : Finset J) : V Q ⊆ G := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact j.property (mem_iUnion.mp hj).2
  have hCover : (⋃ Q : Finset J, V Q) = G := by
    apply Subset.antisymm (iUnion_subset hSub)
    intro x hx
    obtain ⟨U,hU,hxU,hUG⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hG
    let j : J := ⟨⟨U,hU⟩,hUG⟩
    exact mem_iUnion.mpr ⟨{j},mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_singleton_self _,hxU⟩⟩⟩
  have hDir : Directed (· ⊆ ·) V := by
    intro P Q
    refine ⟨P ∪ Q, ?_, ?_⟩
    · exact iUnion₂_mono' fun j hj ↦ ⟨j,Finset.mem_union_left _ hj,Subset.rfl⟩
    · exact iUnion₂_mono' fun j hj ↦ ⟨j,Finset.mem_union_right _ hj,Subset.rfl⟩
  have hUnion (Q : Finset J) :
      V Q = countableBasisUnion X (Q.image (fun j : J ↦ j.1)) := by
    ext x
    simp only [V,countableBasisUnion,mem_iUnion,Finset.mem_image]
    constructor
    · rintro ⟨j,hj,hx⟩
      exact ⟨j.1,⟨j,hj,rfl⟩,hx⟩
    · rintro ⟨u,⟨j,hj,rfl⟩,hx⟩
      exact ⟨j,hj,hx⟩
  have hMeasure : (μ : Measure X) G = ⨆ Q, (μ : Measure X) (V Q) := by
    rw [← hCover,hDir.measure_iUnion]
  rw [hMeasure]
  refine iSup_le fun Q ↦ ?_
  have hV : Tendsto (fun i ↦ (ν i : Measure X) (V Q)) l (𝓝 ((μ : Measure X) (V Q))) := hUnion Q ▸
    h (Q.image (fun j : J ↦ j.1))
  rw [← hV.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun i ↦ measure_mono (hSub Q))

theorem tendsto_normalize_eval_of_tendsto {X I : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {l : Filter I} {μ : FiniteMeasure X} {ν : I → FiniteMeasure X} (hμ : μ ≠ 0)
    (hMass : Tendsto (fun i ↦ (ν i).mass) l (𝓝 μ.mass)) {S : Set X}
    (h : Tendsto (fun i ↦ ν i S) l (𝓝 (μ S))) :
    Tendsto (fun i ↦ (ν i).normalize S) l (𝓝 (μ.normalize S)) := by
  have hNonzero : μ.mass ≠ 0 := μ.mass_nonzero_iff.mpr hμ
  have hEach : ∀ᶠ i in l, ν i ≠ 0 := (hMass.eventually_ne hNonzero).mono
    (fun i hi ↦ (ν i).mass_nonzero_iff.mp hi)
  rw [μ.normalize_eq_of_nonzero hμ]
  refine ((hMass.inv₀ hNonzero).mul h).congr' ?_
  exact hEach.mono fun i hi ↦ ((ν i).normalize_eq_of_nonzero hi S).symm

theorem tendsto_finiteMeasure_of_basisUnions {X I : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X]
    {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {μ : FiniteMeasure X} {ν : I → FiniteMeasure X} (hμ : μ ≠ 0)
    (hMass : Tendsto (fun i ↦ (ν i).mass) l (𝓝 μ.mass))
    (h : ∀ U : Finset (countableBasis X),
      Tendsto (fun i ↦ ν i (countableBasisUnion X U)) l (𝓝 (μ (countableBasisUnion X U)))) :
    Tendsto ν l (𝓝 μ) := by
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto (μ := μ) (μs := ν) hμ).mp
  refine ⟨?_,hMass⟩
  apply tendsto_probabilityMeasure_of_basisUnions
  intro U
  let S := countableBasisUnion X U
  have hNorm := tendsto_normalize_eval_of_tendsto hμ hMass (h U)
  have hCoerce : Tendsto (fun i ↦ ((ν i).normalize S : ℝ≥0∞)) l
      (𝓝 (μ.normalize S : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.tendsto (μ.normalize S)).comp hNorm
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact hCoerce

theorem tendsto_finiteMeasure_of_tendsto_on_piSystem {X I : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X]
    {l : Filter I} [l.IsCountablyGenerated]
    {μ : FiniteMeasure X} {ν : I → FiniteMeasure X} (hμ : μ ≠ 0)
    (hMass : Tendsto (fun i ↦ (ν i).mass) l (𝓝 μ.mass)) {S : Set (Set X)}
    (hPi : IsPiSystem S) (hMeas : ∀ s ∈ S, MeasurableSet s)
    (hBasis : ∀ u : Set X, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u)
    (h : ∀ s ∈ S, Tendsto (fun i ↦ ν i s) l (𝓝 (μ s))) :
    Tendsto ν l (𝓝 μ) := by
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto (μ := μ) (μs := ν) hμ).mp
  exact ⟨hPi.tendsto_probabilityMeasure_of_tendsto_of_mem hMeas hBasis
    (fun s hs ↦ tendsto_normalize_eval_of_tendsto hμ hMass (h s hs)),hMass⟩

end NHBandPoisson
