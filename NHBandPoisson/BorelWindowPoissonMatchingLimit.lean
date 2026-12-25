module

public import NHBandPoisson.GridWindowPoissonMatching
public import NHBandPoisson.BulkBorelWindowObservableLimit

/-! For a fixed bounded Borel window the spectral points can be
matched to Poisson points with arbitrary prescribed displacement
and error probability, uniformly over bulk centers. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

def BulkBorelWindowPoissonMatchingLimit (μ : ∀ W L : ℕ, Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ U : Set ℂ, MeasurableSet U → Bornology.IsBounded U →
        ∀ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ bulk δ,
          let s := Real.sqrt (((W n * L n:ℕ):ℝ) * bulkMeanDensityLimit (W n) z)
          FiniteWindowPoissonMatching (μ (W n) (L n))
            (fun A j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) U r ε

/-- A sufficiently fine fixed grid has the required spatial
resolution and uniformly small total variation of the count vector. -/
theorem exists_eventually_borelWindowGridCountVariation
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)}
    (hCount : BulkPoissonBorelWindowCountVariationLimit μ bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {U : Set ℂ} (hU : MeasurableSet U) (hUB : Bornology.IsBounded U)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ (R : ℝ) (m : ℕ) (cells : Fin (m*m) ≃ Fin m × Fin m),
      0 < R ∧ 0 < m ∧ U ⊆ planarRectangle (-R) R (-R) R ∧ 4*R/(m:ℝ) ≤ r ∧
      ∀ᶠ n in atTop, ∀ z ∈ bulk δ,
        let s := Real.sqrt (((W n * L n:ℕ):ℝ) * bulkMeanDensityLimit (W n) z)
        ∀ S : Set (Fin (m*m) → ℕ),
          |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z
            (fun i ↦ U ∩ planarGridCell R m (cells i))).real S -
            (PlanarPoissonSample.borelWindowCountVectorLaw
              (fun i ↦ U ∩ planarGridCell R m (cells i))).real S| ≤ ε := by
  obtain ⟨R,hR,hUR⟩ := hUB.subset_ball_lt 0 (0:ℂ)
  have hSquare := hUR.trans (ball_subset_planarSquare R)
  obtain ⟨m,hm⟩ := exists_nat_gt (4*R/r)
  have hm₀ : 0 < m := by
    exact_mod_cast ((show 0 ≤ 4*R/r by positivity).trans_lt hm)
  have hmR : 4*R/(m:ℝ) ≤ r := by
    apply (div_le_iff₀ (show 0 < (m:ℝ) by exact_mod_cast hm₀)).mpr
    exact ((div_lt_iff₀ hr).mp hm).le.trans_eq (mul_comm _ _)
  let cells : Fin (m*m) ≃ Fin m × Fin m :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m × Fin m) = m*m)).symm
  let B (i : Fin (m*m)) := U ∩ planarGridCell R m (cells i)
  have hB i : MeasurableSet (B i) := hU.inter (measurableSet_planarGridCell R m (cells i))
  have hBB i : Bornology.IsBounded (B i) := hUB.subset inter_subset_left
  have hEst := Metric.tendstoUniformlyOn_iff.mp
    (hCount δ hδ hδ' W L hW hL hN hScale _ B hB hBB) ε hε
  refine ⟨R,m,cells,hR,hm₀,hSquare,hmR,?_⟩
  filter_upwards [hEst] with n hn
  intro z hz s S
  have h := hn (z,S) ⟨hz,mem_univ S⟩
  rw [dist_comm,Real.dist_eq] at h
  exact h.le

theorem bulkBorelWindowPoissonMatchingLimit_of_counts
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)} [∀ W L, IsProbabilityMeasure (μ W L)]
    (hCount : BulkPoissonBorelWindowCountVariationLimit μ bulkMeanDensityLimit)
    (hNull : ∀ W L : ℕ, 0 < W → 0 < L → ∀ s > 0, ∀ z : ℂ, ∀ B : Set ℂ,
      MeasurableSet B → volume B = 0 → ∀ᵐ A ∂μ W L, scaledBandWindowCount s z B A = 0)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkBorelWindowPoissonMatchingLimit μ := by
  intro δ hδ hδ' W L hW hL hN hScale U hU hUB r hr ε hε
  obtain ⟨R,m,cells,hR,hm₀,hSquare,hmR,hEst⟩ :=
    exists_eventually_borelWindowGridCountVariation hCount hδ hδ' W L hW hL hN hScale hU hUB hr hε
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  filter_upwards [hEst] with n hn
  intro z hz s
  have hW₀ : 0 < W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0 < L n := (by decide : 0 < 4).trans_le (hL n)
  have hN₀ : 0 < ((W n * L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hW₀ hL₀
  have hs : 0 < s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hLower _ (hW n) z hz)))
  apply FiniteWindowPoissonMatching.mono _ hmR (le_refl ε)
  refine gridWindowPoissonMatching_of_counts _ s z hR.le hm₀ cells hU hSquare
    (hNull _ _ hW₀ hL₀ s hs z) ?_
  exact hn z hz

end NHBandPoisson
