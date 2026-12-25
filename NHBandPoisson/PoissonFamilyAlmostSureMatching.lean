module

public import NHBandPoisson.PoissonMultiViewMatching

/-! Shared count labels couple all matrix sizes to a family of planar
Poisson samples. The active finite set of views can grow with the
matching radius. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

open FinitePlanarPoisson (windowState MatchesWithin)
open PlanarPoissonSample (boundedWindowState)

set_option maxHeartbeats 3400000 in
theorem ae_poissonViewsMatching_of_diskGridCountAgreement
    {Ω J : ℕ → Type*} {C : Type*} [Countable C] [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (J n)]
    (μ : ∀ n, Measure (Ω n))
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (target : Y → C → PlanarPoissonSample.State)
    (hT : ∀ c, Measurable (fun y ↦ target y c))
    (hν : ∀ c, ν.map (fun y ↦ target y c) = PlanarPoissonSample.law)
    (active : ℕ → Finset C)
    (X : ∀ n, Ω n → C → J n → ℂ)
    (hNull : ∀ n c, ∀ U : Set ℂ, MeasurableSet U → volume U = 0 →
      ∀ᵐ a ∂μ n, finitePointWindowCount (X n a c) U = 0)
    (d m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (hMesh : ∀ j, 4 * ((j + 1 : ℕ) : ℝ) / (m j : ℝ) ≤ (1 / 2 : ℝ) ^ j)
    (P : Measure ((Y × ℝ) × (∀ n, Ω n)))
    (hP : P.map Prod.fst = ν.prod openUnitUniform)
    (hMarg : ∀ n, P.map (fun p ↦ p.2 n) = μ n)
    (hEq : ∀ᵐ p ∂P, ∀ᶠ n in atTop,
      (fun (c : active (d n)) i ↦ finitePointWindowCount (X n (p.2 n) c.val)
        (diskGridCell (d n + 1) (m (d n)) i)) =
        fun c ↦ PlanarPoissonSample.diskGridCount (d n + 1) (m (d n)) (target p.1.1 c.val)) :
    ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ c : active (d n),
      let k := d n + 1
      let U := ball (0 : ℂ) (k : ℝ)
      MatchesWithin ((1 / 2 : ℝ) ^ d n)
        (windowState U (X n (p.2 n) c.val)) (boundedWindowState k U (target p.1.1 c.val)) := by
  let k (j : ℕ) := j + 1
  let U (j : ℕ) := ball (0 : ℂ) (k j : ℝ)
  let B (j : ℕ) := diskGridCell (k j) (m j)
  have hB (j : ℕ) (i : Fin (m j * m j)) : MeasurableSet (B j i) := measurableSet_diskGridCell _ _ _
  have hSub (j : ℕ) (i : Fin (m j * m j)) : B j i ⊆ U j := diskGridCell_subset_ball _ _ _
  have hQ (j : ℕ) : MeasurableSet (⋃ i,B j i) := MeasurableSet.iUnion (hB j)
  have hCover (j : ℕ) : (⋃ i,B j i)=ᵐ[(volume:Measure ℂ)] U j :=
    iUnion_diskGridCell_ae_eq_ball (k j) (hm j)
  have hAvoid (n : ℕ) (c : C) : ∀ᵐ a ∂μ n,finitePointWindowCount (X n a c) (U (d n) \ ⋃ i,B (d n) i)=0 :=
    hNull n c _ (measurableSet_ball.diff (hQ (d n))) (ae_eq_set.mp (hCover (d n))).2
  let p (n : ℕ) (a : Ω n) (c : C) := windowState (U (d n)) (X n a c)
  let q (j : ℕ) (y : PlanarPoissonSample.State) := boundedWindowState (k j) (U j) y
  have hSource : ∀ᵐ a ∂P,∀ n c,∀ i ∈ Finset.range (p n (a.2 n) c).1,
      ∃ l,(p n (a.2 n) c).2 i∈B (d n) l := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro c
    exact ae_of_ae_map ((measurable_pi_apply n).comp measurable_snd).aemeasurable
      ((hMarg n).symm ▸ ae_windowState_marks_covered_of_count_zero _ (fun a ↦ X n a c) measurableSet_ball
        (hQ (d n)) (hAvoid n c))
  have hPt : P.map (fun a ↦ a.1.1)=ν := by
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hP,Measure.map_fst_prod,measure_univ,one_smul]
  have hY (c : C) : P.map (fun a ↦ target a.1.1 c)=PlanarPoissonSample.law := by
    change P.map ((fun y : Y ↦ target y c) ∘ (fun a ↦ a.1.1)) = _
    have hF : Measurable (fun a : (Y × ℝ) × (∀ n,Ω n) ↦ a.1.1) :=
      measurable_fst.comp measurable_fst
    rw [← Measure.map_map (hT c) hF,hPt,hν c]
  have hTargetLaw : ∀ᵐ y ∂PlanarPoissonSample.law,∀ j,
      ∀ i ∈ Finset.range (q j y).1,∃ l,(q j y).2 i∈B j l :=
    ae_all_iff.mpr fun j ↦ PlanarPoissonSample.ae_boundedWindowState_marks_covered (k j)
      measurableSet_ball Subset.rfl (hQ j) (hCover j)
  have hTarget : ∀ᵐ a ∂P,∀ (c : C) (j : ℕ),
      ∀ i ∈ Finset.range (q j (target a.1.1 c)).1,∃ l,(q j (target a.1.1 c)).2 i∈B j l := by
    rw [ae_all_iff]
    intro c
    exact ae_of_ae_map ((hT c).comp (measurable_fst.comp measurable_fst)).aemeasurable
      ((hY c).symm ▸ hTargetLaw)
  filter_upwards [hEq,hSource,hTarget] with a ha hSrc hTar
  filter_upwards [ha] with n he c
  have hCountEq : PlanarVagueMeasure.borelWindowCountVector (B (d n))
      (FinitePlanarPoisson.configuration (p n (a.2 n) c.val)) =
    PlanarVagueMeasure.borelWindowCountVector (B (d n)) (FinitePlanarPoisson.configuration (q (d n) (target a.1.1 c.val))) := by
    change PlanarVagueMeasure.borelWindowCountVector (B (d n))
      (FinitePlanarPoisson.configuration (windowState (U (d n)) (X n (a.2 n) c.val))) = _
    rw [borelWindowCountVector_windowState (hB (d n)) measurableSet_ball (hSub (d n))]
    exact congrFun he c
  exact matchesWithin_of_equal_borelWindowCountVectors (p n (a.2 n) c.val) (q (d n) (target a.1.1 c.val))
    (hB (d n)) (pairwise_disjoint_diskGridCell _ _) (hSrc n c.val) (hTar c.val (d n)) hCountEq
    (fun _ _ _ hu hv ↦ (norm_sub_le_of_mem_diskGridCell hu hv).trans (hMesh (d n)))

set_option maxHeartbeats 2400000 in
theorem exists_fullSequencePoissonViewsMatching_of_diskGridCounts
    {Ω J : ℕ → Type*} {C : Type*} [Countable C] [∀ n,MeasurableSpace (Ω n)] [∀ n,Fintype (J n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (target : Y → C → PlanarPoissonSample.State)
    (hT : ∀ c,Measurable (fun y ↦ target y c))
    (hν : ∀ c,ν.map (fun y ↦ target y c)=PlanarPoissonSample.law)
    (active : ℕ → Finset C)
    (X : ∀ n,Ω n → C → J n → ℂ) (hX : ∀ n c,Measurable (fun a ↦ X n a c))
    (hNull : ∀ n c,∀ U : Set ℂ,MeasurableSet U → volume U=0 →
      ∀ᵐ a ∂μ n,finitePointWindowCount (X n a c) U=0)
    (hVar : ∀ j k m : ℕ,0<m → ∀ ε>0,∀ᶠ n in atTop,
      ∀ S : Set ((c : active j) → Fin (m*m) → ℕ),
        |((μ n).map (fun a (c : active j) i ↦ finitePointWindowCount (X n a c.val) (diskGridCell k m i))).real S -
          (ν.map (fun (y : Y) (c : active j) ↦
            PlanarPoissonSample.diskGridCount k m (target y c.val))).real S|≤ε) :
    ∃ d : ℕ → ℕ,Tendsto d atTop atTop ∧
      ∃ P : Measure ((Y × ℝ) × (∀ n,Ω n)),
        P.map Prod.fst = ν.prod openUnitUniform ∧
          (∀ n,P.map (fun p ↦ p.2 n)=μ n) ∧
          ∀ᵐ p ∂P,∀ᶠ n in atTop,∀ c : active (d n),
            let k := d n+1
            let U := ball (0:ℂ) (k:ℝ)
            MatchesWithin ((1/2:ℝ)^(d n))
              (windowState U (X n (p.2 n) c.val)) (boundedWindowState k U (target p.1.1 c.val)) := by
  let k (j : ℕ) := j+1
  let r (j : ℕ) := (1/2:ℝ)^j
  choose m hm hMesh using fun j ↦ exists_diskGridResolution (k j) (show 0<r j by unfold r; positivity)
  let I (j : ℕ) := Fin (m j*m j)
  let B (j : ℕ) := diskGridCell (k j) (m j)
  let f (j n : ℕ) (a : Ω n) (c : active j) (i : I j) := finitePointWindowCount (X n a c.val) (B j i)
  let g (j : ℕ) (q : Y) (c : active j) :=
    PlanarPoissonSample.diskGridCount (k j) (m j) (target q c.val)
  have hB (j : ℕ) (i : I j) : MeasurableSet (B j i) := measurableSet_diskGridCell _ _ _
  have hf (j n : ℕ) : Measurable (f j n) := Measurable.of_eval fun c ↦ Measurable.of_eval fun i ↦
    FinitePlanarPoisson.measurable_finitePointWindowCount (hX n c.val) (hB j i)
  have hg (j : ℕ) : Measurable (g j) := Measurable.of_eval fun c ↦
    (PlanarPoissonSample.measurable_diskGridCount _ _).comp (hT c.val)
  obtain ⟨d,hd,P,hP,hMarg,hEq⟩ := exists_fullSequenceCommonUniformLabelCoupling
    μ ν f g hf hg (fun j ↦ hVar j (k j) (m j) (hm j))
  exact ⟨d, hd, P, hP, hMarg,
    ae_poissonViewsMatching_of_diskGridCountAgreement μ ν target hT hν active X hNull d m hm hMesh P hP hMarg hEq⟩

theorem exists_fullSequencePoissonFamilyMatching_of_diskGridCounts
    {Ω J : ℕ → Type*} {C : Type*} [Countable C] [∀ n,MeasurableSpace (Ω n)] [∀ n,Fintype (J n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (ν : Measure (C → PlanarPoissonSample.State)) [IsProbabilityMeasure ν]
    (hν : ∀ c,ν.map (fun y ↦ y c)=PlanarPoissonSample.law)
    (active : ℕ → Finset C)
    (X : ∀ n,Ω n → C → J n → ℂ) (hX : ∀ n c,Measurable (fun a ↦ X n a c))
    (hNull : ∀ n c,∀ U : Set ℂ,MeasurableSet U → volume U=0 →
      ∀ᵐ a ∂μ n,finitePointWindowCount (X n a c) U=0)
    (hVar : ∀ j k m : ℕ,0<m → ∀ ε>0,∀ᶠ n in atTop,
      ∀ S : Set ((c : active j) → Fin (m*m) → ℕ),
        |((μ n).map (fun a (c : active j) i ↦ finitePointWindowCount (X n a c.val) (diskGridCell k m i))).real S -
          (ν.map (fun (y : C → PlanarPoissonSample.State) (c : active j) ↦
            PlanarPoissonSample.diskGridCount k m (y c.val))).real S|≤ε) :
    ∃ d : ℕ → ℕ,Tendsto d atTop atTop ∧
      ∃ P : Measure ((((C → PlanarPoissonSample.State) × ℝ)) × (∀ n,Ω n)),
        P.map Prod.fst = ν.prod openUnitUniform ∧
          (∀ n,P.map (fun p ↦ p.2 n)=μ n) ∧
          ∀ᵐ p ∂P,∀ᶠ n in atTop,∀ c : active (d n),
            let k := d n+1
            let U := ball (0:ℂ) (k:ℝ)
            MatchesWithin ((1/2:ℝ)^(d n))
              (windowState U (X n (p.2 n) c.val)) (boundedWindowState k U (p.1.1 c.val)) :=
  exists_fullSequencePoissonViewsMatching_of_diskGridCounts μ ν (fun y c ↦ y c)
    measurable_pi_apply hν active X hX hNull hVar

end NHBandPoisson
