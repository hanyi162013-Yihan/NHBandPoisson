module

public import NHBandPoisson.PoissonFamilyAlmostSureMatching

/-! Extra countable labels can be coupled together with the grid counts.
The same realization then gives both geometric matching and label agreement. -/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open FinitePlanarPoisson (windowState MatchesWithin)
open PlanarPoissonSample (boundedWindowState)

set_option maxHeartbeats 5500000 in
theorem exists_fullSequencePoissonViewsMatching_withLabels_of_diskGridCounts
    {Ω J K : ℕ → Type*} {C : Type*} [Countable C]
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (J n)]
    [∀ j, Countable (K j)] [∀ j, MeasurableSpace (K j)] [∀ j, DiscreteMeasurableSpace (K j)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (target : Y → C → PlanarPoissonSample.State)
    (hT : ∀ c, Measurable (fun y ↦ target y c))
    (hν : ∀ c, ν.map (fun y ↦ target y c) = PlanarPoissonSample.law)
    (active : ℕ → Finset C)
    (X : ∀ n, Ω n → C → J n → ℂ) (hX : ∀ n c, Measurable (fun a ↦ X n a c))
    (hNull : ∀ n c, ∀ U : Set ℂ, MeasurableSet U → volume U = 0 →
      ∀ᵐ a ∂μ n, finitePointWindowCount (X n a c) U = 0)
    (F : ∀ j n, Ω n → K j) (G : ∀ j, Y → K j)
    (hF : ∀ j n, Measurable (F j n)) (hG : ∀ j, Measurable (G j))
    (hVar : ∀ j k m : ℕ, 0 < m → ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ S : Set (((c : active j) → Fin (m * m) → ℕ) × K j),
        |((μ n).map (fun a ↦
            ((fun (c : active j) i ↦ finitePointWindowCount (X n a c.val) (diskGridCell k m i)), F j n a))).real S -
          (ν.map (fun y ↦ ((fun (c : active j) ↦ PlanarPoissonSample.diskGridCount k m (target y c.val)), G j y))).real S| ≤ ε) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∃ P : Measure ((Y × ℝ) × (∀ n, Ω n)),
        P.map Prod.fst = ν.prod openUnitUniform ∧
          (∀ n, P.map (fun p ↦ p.2 n) = μ n) ∧
          ∀ᵐ p ∂P, ∀ᶠ n in atTop, F (d n) n (p.2 n) = G (d n) p.1.1 ∧
            ∀ c : active (d n),
              let k := d n + 1
              let U := ball (0 : ℂ) (k : ℝ)
              MatchesWithin ((1 / 2 : ℝ) ^ d n)
                (windowState U (X n (p.2 n) c.val)) (boundedWindowState k U (target p.1.1 c.val)) := by
  let k (j : ℕ) := j + 1
  let r (j : ℕ) := (1 / 2 : ℝ) ^ j
  choose m hm hMesh using fun j ↦ exists_diskGridResolution (k j) (show 0 < r j by unfold r; positivity)
  let B (j : ℕ) := diskGridCell (k j) (m j)
  let f (j n : ℕ) (a : Ω n) (c : active j) (i : Fin (m j * m j)) :=
    finitePointWindowCount (X n a c.val) (B j i)
  let g (j : ℕ) (q : Y) (c : active j) := PlanarPoissonSample.diskGridCount (k j) (m j) (target q c.val)
  have hf j n : Measurable (f j n) := measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun i ↦
    FinitePlanarPoisson.measurable_finitePointWindowCount (hX n c.val) (measurableSet_diskGridCell _ _ i)
  have hg j : Measurable (g j) := measurable_pi_iff.mpr fun c ↦
    (PlanarPoissonSample.measurable_diskGridCount _ _).comp (hT c.val)
  obtain ⟨d, hd, P, hP, hMarg, hEq⟩ := exists_fullSequenceCommonUniformLabelCoupling μ ν
    (fun j n a ↦ (f j n a, F j n a)) (fun j y ↦ (g j y, G j y))
    (fun j n ↦ (hf j n).prodMk (hF j n)) (fun j ↦ (hg j).prodMk (hG j))
    (fun j ↦ hVar j (k j) (m j) (hm j))
  have hMatch := ae_poissonViewsMatching_of_diskGridCountAgreement μ ν target hT hν active X hNull
    d m hm hMesh P hP hMarg (hEq.mono fun _ hp ↦ hp.mono fun _ hn ↦ congrArg Prod.fst hn)
  refine ⟨d, hd, P, hP, hMarg, ?_⟩
  filter_upwards [hEq, hMatch] with p hp hm'
  filter_upwards [hp, hm'] with n hn hMatchN
  exact ⟨congrArg Prod.snd hn, hMatchN⟩

end NHBandPoisson
