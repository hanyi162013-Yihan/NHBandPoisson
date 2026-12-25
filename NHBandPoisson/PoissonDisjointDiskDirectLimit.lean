module

public import NHBandPoisson.PoissonDisjointWindowDirectLimit

/-! A direct count proof for disjoint unfolded disks using the
finite-array total variation estimate and the Gaussian path moments. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem tendstoUniformly_disjointDiskCountVectorLaw_of_bulkLower
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (hLower : ∀ W : ℕ,0<W→∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (W L : ℕ→ℕ) (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {I : Type*} [Fintype I] (u : I→ℂ) (r : I→ℝ) (hr : ∀ i,0<r i)
    (hDis : Pairwise (fun i j ↦ Disjoint (ball (u i) (r i)) (ball (u j) (r j)))) :
    let B := fun i ↦ ball (u i) (r i)
    let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    TendstoUniformly (fun n S ↦ (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
      (s n) (z n) B).real S) (fun S ↦ (planarPoissonWindowCountVectorLaw B).real S) atTop :=
  tendstoUniformly_disjointWindowCountVectorLaw_of_bulkLower hδ hδ' hc hLower
    W L z hz hW hL hN hScale (fun i ↦ ball (u i) (r i))
    (fun _ ↦ measurableSet_ball) (fun _ ↦ isBounded_ball) hDis

/-- The direct count-vector limit for disjoint disks, uniformly over
every bulk center and count event. -/
def BulkPoissonDisjointDiskCountLimit (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ (k : ℕ) (u : Fin k→ℂ) (r : Fin k→ℝ), (∀ i,0<r i) →
      Pairwise (fun i j ↦ Disjoint (ball (u i) (r i)) (ball (u j) (r j))) →
      let B := fun i ↦ ball (u i) (r i)
      TendstoUniformlyOn (fun n (p : ℂ×Set (Fin k→ℕ)) ↦
        (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
          (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 B).real p.2)
        (fun p ↦ (planarPoissonWindowCountVectorLaw B).real p.2) atTop (bulk δ×ˢuniv)

theorem bulkPoissonDisjointDiskCountLimit_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPoissonDisjointDiskCountLimit bulkMeanDensityLimit := by
  intro δ hδ hδ' W L hW hL hN hScale k u r _ hDis B
  exact bulkPoissonDisjointWindowCountLimit_of_bulkLower hLower δ hδ hδ' W L hW hL hN hScale
    k B (fun _ ↦ measurableSet_ball) (fun _ ↦ isBounded_ball) hDis

end NHBandPoisson
