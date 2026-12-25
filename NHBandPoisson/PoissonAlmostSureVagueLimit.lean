module

public import NHBandPoisson.PoissonAlmostSureMatching
public import NHBandPoisson.PoissonMatchingVagueConvergence

/-! A subsequence of the unfolded spectra converges vaguely almost
surely when realized jointly with one unit planar Poisson sample. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

def BulkPoissonAlmostSureVagueLimit (μ : ∀ W L : ℕ, Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ P : Measure (PlanarPoissonSample.State × (∀ j, BandMatrix (W (φ j)) (L (φ j)))),
            P.map Prod.fst = PlanarPoissonSample.law ∧
              (∀ j, P.map (fun p ↦ p.2 j) = μ (W (φ j)) (L (φ j))) ∧
              ∀ᵐ p ∂P,
                Tendsto (fun j ↦
                  let s := Real.sqrt (((W (φ j) * L (φ j):ℕ):ℝ) * bulkMeanDensityLimit (W (φ j)) (z (φ j)))
                  PlanarVagueMeasure.ofFinite
                    (fun i ↦ (s:ℂ)*(orderedEigenvalues (p.2 j) i-z (φ j))))
                  atTop (𝓝 (PlanarPoissonSample.configuration p.1))

theorem bulkPoissonAlmostSureVagueLimit_of_matching
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)}
    (hMatch : BulkPoissonAlmostSureMatching μ) :
    BulkPoissonAlmostSureVagueLimit μ := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  obtain ⟨φ,hφ,P,hLaw,hMarg,hEv⟩ := hMatch δ hδ hδ' W L hW hL hN hScale z hz
  refine ⟨φ,hφ,P,hLaw,hMarg,?_⟩
  filter_upwards [hEv] with p hp
  exact tendsto_configuration_of_matchesWithin_expandingBall _ p.1
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)) hp

end NHBandPoisson
