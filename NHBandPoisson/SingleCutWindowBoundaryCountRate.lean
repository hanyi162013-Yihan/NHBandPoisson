module

public import NHBandPoisson.SingleCutWindowBoundaryRate
public import NHBandPoisson.SingleCutDiskCountRate

/-! The quantitative single-cut comparison for joint counts in
bounded Borel windows, including overlapping windows. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology BigOperators

namespace NHBandPoisson

def BulkCutPairBorelWindowBoundaryRate (I : Type*) [Fintype I] (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∃ C≥0,∃ D>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop → SingleCutBandwidthScale W L →
      ∀ R>0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ (B : I→Set ℂ),
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) R) →
        ∀ S : Set (I→ℕ),
        let N := W n*L n
        let r := (N:ℝ)⁻¹
        let s := Real.sqrt ((N:ℝ)*ν (W n) z)
        |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S-
          (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S|≤
          C*(∑ i,volume.real (thickening r (frontier (B i))))+
          D*(∑ i,volume.real (B i))*singleCutBandwidthRatio (W n) N

theorem bulkCutPairBorelWindowBoundaryRate_of_bulkLower {I : Type*} [Fintype I] {ν : ℕ→ℂ→ℝ}
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    BulkCutPairBorelWindowBoundaryRate I ν := by
  intro δ hδ hδ'
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,D,hD,hGap⟩ := exists_cutPair_unfoldedWindowGap_le_frontier_thickening hδ hδ' hc hLower
  refine ⟨C,hC,D,hD,?_⟩
  intro W L hW hL hN hScale R hR
  filter_upwards [hGap W L hW hL hN hScale R hR] with n hn z hz B hB hBR S N r s
  refine (abs_cutPair_scaledWindowCountVectorLaw_sub_le_expected
    (W:=W n) (L:=L n) s z hB S).trans ?_
  calc
    _≤∑ i,(C*volume.real (thickening r (frontier (B i)))+
        D*volume.real (B i)*singleCutBandwidthRatio (W n) N) :=
      Finset.sum_le_sum fun i _ ↦ hn z hz (B i) (hB i) (hBR i)
    _=_ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]

end NHBandPoisson
