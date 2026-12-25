module

public import NHBandPoisson.MonotoneAtTopDiagonal
public import Mathlib.Topology.Bases
public import Mathlib.Data.Finset.Lattice.Fold

/-! When each fixed replicate law converges uniformly in the model
parameter, one increasing replicate schedule reaches its limiting law. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem exists_monotone_atTop_diagonal_uniform_neighborhoods
    {ι X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : ℕ → Set ι} (hS : Monotone S)
    {P : ℕ → ι → ℕ → X} {Q : ℕ → X} {L : X} (hQ : Tendsto Q atTop (𝓝 L))
    (hP : ∀ W k : ℕ, ∀ U ∈ 𝓝 (Q W), ∀ᶠ n in atTop, ∀ i ∈ S k, P n i W ∈ U) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ k : ℕ, ∀ U ∈ 𝓝 L, ∀ᶠ n in atTop, ∀ i ∈ S k, P n i (N n) ∈ U := by
  classical
  obtain ⟨V,hV,hBasis⟩ := (nhds_basis_opens L).exists_antitone_subbasis
  choose b hb using fun j ↦ eventually_atTop.mp (hQ.eventually ((hV j).2.mem_nhds (hV j).1))
  let M (j : ℕ) := (Finset.range (j+1)).sup b+j
  have hM₀ (j : ℕ) : (Finset.range (j+1)).sup b ≥ b j :=
    Finset.le_sup (f:=b) (Finset.mem_range.mpr j.lt_succ_self)
  have hM₁ (j : ℕ) : b j ≤ M j := by
    have hj := hM₀ j
    unfold M
    omega
  have hM₂ (j : ℕ) : j ≤ M j := by unfold M; omega
  have hMono : Monotone M := by
    intro j k hjk
    exact Nat.add_le_add (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hjk))) hjk
  have hM : Tendsto M atTop atTop := tendsto_atTop_mono hM₂ tendsto_id
  have hEv (j : ℕ) : ∀ᶠ n in atTop, ∀ i ∈ S j, P n i (M j) ∈ V j :=
    hP (M j) j (V j) ((hV j).2.mem_nhds (hb j (M j) (hM₁ j)))
  obtain ⟨N,hNMono,hN,hApp⟩ := exists_monotone_atTop_diagonal hEv
  refine ⟨M ∘ N,hMono.comp hNMono,hM.comp hN,?_⟩
  intro k U hU
  obtain ⟨j,hj⟩ := hBasis.mem_iff.mp hU
  filter_upwards [hApp,hN.eventually (eventually_ge_atTop k),hN.eventually (eventually_ge_atTop j)]
    with n hApp hk hJ i hi
  exact hj (hBasis.antitone hJ (hApp i (hS hk hi)))

end NHBandPoisson
