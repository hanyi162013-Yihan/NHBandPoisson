module

public import NHBandPoisson.PoissonFullSequenceMatching
public import NHBandPoisson.PoissonMatchingVagueConvergence

/-! The full sequence of unfolded spectra converges vaguely almost
surely on a space carrying the original matrix marginals and a
single unit planar Poisson sample. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

def BulkPoissonFullSequenceVagueLimit (μ : ∀ W L : ℕ, Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∃ P : Measure ((PlanarPoissonSample.State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
          P.map (fun p ↦ p.1.1) = PlanarPoissonSample.law ∧
            (∀ n, P.map (fun p ↦ p.2 n) = μ (W n) (L n)) ∧
            ∀ᵐ p ∂P,
              Tendsto (fun n ↦
                let s := Real.sqrt (((W n * L n:ℕ):ℝ) * bulkMeanDensityLimit (W n) (z n))
                PlanarVagueMeasure.ofFinite
                  (fun i ↦ (s:ℂ)*(orderedEigenvalues (p.2 n) i-z n)))
                atTop (𝓝 (PlanarPoissonSample.configuration p.1.1))

theorem bulkPoissonFullSequenceVagueLimit_of_matching
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)}
    (hMatch : BulkPoissonFullSequenceMatching μ) :
    BulkPoissonFullSequenceVagueLimit μ := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  obtain ⟨d,hd,P,hP,hMarg,hEv⟩ := hMatch δ hδ hδ' W L hW hL hN hScale z hz
  refine ⟨P,?_,hMarg,?_⟩
  · change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hP,Measure.map_fst_prod,measure_univ,one_smul]
  have hk : Tendsto (fun n ↦ d n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (d n)) hd
  have hr : Tendsto (fun n ↦ (1/2:ℝ)^(d n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hd
  filter_upwards [hEv] with p hp
  exact tendsto_configuration_of_matchesWithin_expandingBalls _ p.1.1 _ hk hr hp

end NHBandPoisson
