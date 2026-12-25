module

public import NHBandPoisson.BulkSparseSwitchWindowDiagonal
public import NHBandPoisson.EquallySpacedSparseSwitchWindows

/-! A positive prescribed rate can be realized by equally spaced
matrix windows, with the whole observation region shrinking in
physical coordinates. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped NNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

set_option synthInstance.maxSize 1024

theorem exists_tendsto_bandJointEquallySpacedSparseSwitchProbability
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n))
    {q : ℝ≥0} (hq : 0 < q) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ sparseSwitchWindowExtent (equallySpacedSwitchWindowStart (k n))
        (fun _ : Fin (k n+1) ↦ equalSparseSwitchWindowLength q (k n))/s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointSparseSwitchProbability (W := W n) (L := L n) (s n) (z n)
        (equallySpacedSwitchWindowStart (k n)) (fun _ : Fin (k n+1) ↦ equalSparseSwitchWindowLength q (k n)))
        atTop (𝓝 (diagonalSparseSwitchProbability (aggregateSwitchMarkProbability q))) :=
  exists_tendsto_bandJointSparseSwitchProbability hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
    equallySpacedSwitchWindowStart (fun k _ ↦ equalSparseSwitchWindowLength q k)
    (fun k _ ↦ equalSparseSwitchWindowLength_pos hq k) (aggregateSwitchMarkProbability q)
    (tendsto_poissonEquallySpacedSparseSwitchProbability hq)

end NHBandPoisson
