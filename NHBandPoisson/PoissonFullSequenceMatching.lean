module

public import NHBandPoisson.PoissonMultiViewMatching

/-! Couple every matrix in a sequence to one unit planar Poisson
sample, with almost-sure spatial matching on slowly expanding disks. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

open FinitePlanarPoisson (windowState MatchesWithin)
open PlanarPoissonSample (boundedWindowState)

def BulkPoissonFullSequenceMatching (μ : ∀ W L : ℕ, Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
          ∃ P : Measure ((PlanarPoissonSample.State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
            P.map Prod.fst = PlanarPoissonSample.law.prod openUnitUniform ∧
              (∀ n, P.map (fun p ↦ p.2 n) = μ (W n) (L n)) ∧
              ∀ᵐ p ∂P, ∀ᶠ n in atTop,
                let s := Real.sqrt (((W n * L n:ℕ):ℝ) * bulkMeanDensityLimit (W n) (z n))
                let k := d n + 1
                let U := ball (0:ℂ) (k:ℝ)
                MatchesWithin ((1/2:ℝ)^(d n))
                  (windowState U (fun i ↦ (s:ℂ)*(orderedEigenvalues (p.2 n) i-z n)))
                  (boundedWindowState k U p.1.1)

set_option maxHeartbeats 2600000 in
theorem bulkPoissonFullSequenceMatching_of_borelCounts
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)} [∀ W L, IsProbabilityMeasure (μ W L)]
    (hCounts : BulkPoissonBorelWindowCountVariationLimit μ bulkMeanDensityLimit)
    (hNull : ∀ W L : ℕ, 0 < W → 0 < L → ∀ s > 0, ∀ z : ℂ, ∀ U : Set ℂ,
      MeasurableSet U → volume U = 0 → ∀ᵐ A ∂μ W L, scaledBandWindowCount s z U A = 0)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkPoissonFullSequenceMatching μ := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let μₙ (n : ℕ) := μ (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) (_ : Unit) :=
    fun i ↦ (s n:ℂ)*(orderedEigenvalues A i-z n)
  have hX (n : ℕ) (u : Unit) : Measurable (fun A ↦ X n A u) := measurable_unfoldedRingEigenvalues _ _
  obtain ⟨c,hc,hPos⟩ := hLower δ hδ hδ'
  have hAvoid (n : ℕ) (u : Unit) (U : Set ℂ) (hU : MeasurableSet U) (hZero : volume U=0) :
      ∀ᵐ A ∂μₙ n, finitePointWindowCount (X n A u) U = 0 := by
    have hW₀ := Nat.succ_le_iff.mp (hW n)
    have hL₀ := (by decide : 0 < 4).trans_le (hL n)
    have hN₀ : 0 < ((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hW₀ hL₀
    have hs : 0 < s n := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hPos _ (hW n) _ (hz n))))
    exact hNull _ _ hW₀ hL₀ _ hs _ _ hU hZero
  have hVar (k m : ℕ) (_ : 0 < m) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ S : Set (Unit → Fin (m*m) → ℕ),
        |((μₙ n).map (fun A u i ↦ finitePointWindowCount (X n A u) (diskGridCell k m i))).real S -
          (PlanarPoissonSample.law.map (fun q (_ : Unit) ↦ PlanarPoissonSample.diskGridCount k m q)).real S| ≤ ε := by
    let B := diskGridCell k m
    have hB := measurableSet_diskGridCell k m
    have hBb (i : Fin (m*m)) : Bornology.IsBounded (B i) :=
      isBounded_ball.subset (diskGridCell_subset_ball k m i)
    have h := Metric.tendstoUniformlyOn_iff.mp (hCounts δ hδ hδ' W L hW hL hN hScale _ B hB hBb) ε hε
    let D (x : Fin (m*m) → ℕ) (_ : Unit) := x
    have hD : Measurable D := Measurable.of_eval fun _ ↦ measurable_id
    filter_upwards [h] with n hn
    intro S
    let F (A : BandMatrix (W n) (L n)) (i : Fin (m*m)) := scaledBandWindowCount (s n) (z n) (B i) A
    have hF : Measurable F := measurable_scaledBandWindowCountVector _ _ hB
    have hS : MeasurableSet S := MeasurableSet.of_discrete
    change |((μₙ n).map (D ∘ F)).real S -
      (PlanarPoissonSample.law.map (D ∘ PlanarPoissonSample.diskGridCount k m)).real S| ≤ ε
    rw [← Measure.map_map hD hF,← Measure.map_map hD (PlanarPoissonSample.measurable_diskGridCount _ _),
      Measure.real,Measure.real,Measure.map_apply hD hS,Measure.map_apply hD hS,
      ← Measure.real,← Measure.real,PlanarPoissonSample.map_law_diskGridCount]
    have he := hn (z n,D ⁻¹' S) ⟨hz n,mem_univ _⟩
    rw [dist_comm,Real.dist_eq] at he
    exact he.le
  obtain ⟨d,hd,P,hP,hMarg,hMatch⟩ :=
    exists_fullSequencePoissonMultiViewMatching_of_diskGridCounts μₙ X hX hAvoid hVar
  refine ⟨d,hd,P,hP,hMarg,?_⟩
  filter_upwards [hMatch] with p hp
  exact hp.mono fun n hn ↦ hn ()

end NHBandPoisson
