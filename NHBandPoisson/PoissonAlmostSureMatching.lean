module

public import NHBandPoisson.FullPlanarPoissonMatchingLimit
public import NHBandPoisson.JointPlanarPoissonMatching

/-! Along a subsequence, all sufficiently large spectra can be
matched to the same unit planar Poisson sample on expanding disks. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

open FinitePlanarPoisson (windowState MatchesWithin)
open PlanarPoissonSample (boundedWindowState)

private theorem exists_strictMono_diagonal {P : ℕ → ℕ → Prop}
    (h : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P j (φ j) := by
  choose b hb using fun j ↦ eventually_atTop.mp (h j)
  let φ : ℕ → ℕ := Nat.rec (b 0) (fun j a ↦ max (b (j+1)) (a+1))
  have hφ j : b j ≤ φ j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  refine ⟨φ,strictMono_nat_of_lt_succ (fun j ↦ ?_),fun j ↦ hb j _ (hφ j)⟩
  exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)

def BulkPoissonAlmostSureMatching (μ : ∀ W L : ℕ, Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ P : Measure (PlanarPoissonSample.State × (∀ j, BandMatrix (W (φ j)) (L (φ j)))),
            P.map Prod.fst = PlanarPoissonSample.law ∧
              (∀ j, P.map (fun p ↦ p.2 j) = μ (W (φ j)) (L (φ j))) ∧
              ∀ᵐ p ∂P, ∀ᶠ j in atTop,
                let s := Real.sqrt (((W (φ j) * L (φ j):ℕ):ℝ) * bulkMeanDensityLimit (W (φ j)) (z (φ j)))
                let U := ball (0:ℂ) ((j+1:ℕ):ℝ)
                MatchesWithin ((1/2:ℝ)^j)
                  (windowState U (fun i ↦ (s:ℂ)*(orderedEigenvalues (p.2 j) i-z (φ j))))
                  (boundedWindowState (j+1) U p.1)

theorem bulkPoissonAlmostSureMatching_of_fullWindowMatching
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)} [∀ W L, IsProbabilityMeasure (μ W L)]
    (hMatch : BulkBorelWindowFullPlanarPoissonMatchingLimit μ) :
    BulkPoissonAlmostSureMatching μ := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  let k (j : ℕ) := j+1
  let U (j : ℕ) := ball (0:ℂ) (k j:ℝ)
  let ε (j : ℕ) := (1/2:ℝ)^j
  let s (n : ℕ) := Real.sqrt (((W n * L n:ℕ):ℝ) * bulkMeanDensityLimit (W n) (z n))
  have hU (j : ℕ) : MeasurableSet (U j) := measurableSet_ball
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hEv (j : ℕ) : ∀ᶠ n in atTop,
      FullPlanarWindowPoissonMatching (μ (W n) (L n)) (s n) (z n) (U j) (k j) (ε j) (ε j) := by
    filter_upwards [hMatch δ hδ hδ' W L hW hL hN hScale (U j) (hU j) (k j) (Subset.rfl)
      (ε j) (hε j) (ε j) (hε j)] with n hn
    exact hn (z n) (hz n)
  obtain ⟨φ,hφ,hMatches⟩ := exists_strictMono_diagonal hEv
  have hSum : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact ⟨φ,hφ,exists_jointPlanarPoissonMatching_ae_eventually
    (fun j ↦ μ (W (φ j)) (L (φ j))) (s ∘ φ) (z ∘ φ) U hU k ε ε
    (fun j ↦ (hε j).le) hSum hMatches⟩

end NHBandPoisson
