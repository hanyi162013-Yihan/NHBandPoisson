module

public import NHBandPoisson.FiniteProductMeasureReal
public import Mathlib.Topology.Constructions

/-! A finite tuple of observations concentrates at a fixed tuple if each
coordinate concentrates at its corresponding limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_measureReal_outside_nhds_pi
    {I : Type*} [Fintype I] {Z : I → Type*} [∀ j, TopologicalSpace (Z j)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (D : ∀ n, Ω n → Π j, Z j) (c : Π j, Z j)
    (hEach : ∀ j (B : Set (Z j)), B ∈ 𝓝 (c j) →
      Tendsto (fun n ↦ (μ n).real {x | D n x j ∉ B}) atTop (𝓝 0))
    {V : Set (Π j, Z j)} (hV : V ∈ 𝓝 c) :
    Tendsto (fun n ↦ (μ n).real {x | D n x ∉ V}) atTop (𝓝 0) := by
  rw [nhds_pi] at hV
  obtain ⟨J, _, B, hB, hSub⟩ := Filter.mem_pi.mp hV
  let E (n : ℕ) (j : I) := {x : Ω n | j ∈ J ∧ D n x j ∉ B j}
  have hVar j : Tendsto (fun n ↦ (μ n).real (E n j)) atTop (𝓝 0) := by
    classical
    by_cases hj : j ∈ J
    · simpa only [E, hj, true_and] using hEach j (B j) (hB j)
    · simpa only [E, hj, false_and, Set.ofPred_false, measureReal_empty] using tendsto_const_nhds
  have hSum : Tendsto (fun n ↦ ∑ j, (μ n).real (E n j)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ ↦ hVar j)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
  refine Eventually.of_forall fun n ↦ (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (E n))
  intro x hx
  by_contra! hn
  apply hx
  apply hSub
  exact fun j hj ↦ by_contra fun hNot ↦ hn (mem_iUnion.mpr ⟨j, hj, hNot⟩)

end NHBandPoisson
