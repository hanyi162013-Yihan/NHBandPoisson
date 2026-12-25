module

public import NHBandPoisson.FullSequenceLabelCoupling
public import NHBandPoisson.PoissonDiskGridCells
public import NHBandPoisson.FiniteWindowMeanIntensity

/-! Simultaneous almost-sure matching of a finite set of point
configurations derived from the same random source. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

open FinitePlanarPoisson (windowState MatchesWithin)
open PlanarPoissonSample (boundedWindowState)

theorem exists_diskGridResolution (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, 0 < m ∧ 4*(k:ℝ)/(m:ℝ) ≤ r := by
  obtain ⟨m,hm⟩ := exists_nat_gt (4*(k:ℝ)/r)
  have hm₀ : 0 < m := by exact_mod_cast ((show 0 ≤ 4*(k:ℝ)/r by positivity).trans_lt hm)
  refine ⟨m,hm₀,(div_le_iff₀ (show 0 < (m:ℝ) by exact_mod_cast hm₀)).mpr ?_⟩
  exact ((div_lt_iff₀ hr).mp hm).le.trans_eq (mul_comm _ _)

set_option maxHeartbeats 2300000 in
theorem exists_fullSequencePoissonMultiViewMatching_of_diskGridCounts
    {Ω J : ℕ → Type*} {C : Type*} [∀ n,MeasurableSpace (Ω n)]
    [∀ n,Fintype (J n)] [Fintype C]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → C → J n → ℂ)
    (hX : ∀ n c, Measurable (fun a ↦ X n a c))
    (hNull : ∀ n c, ∀ U : Set ℂ, MeasurableSet U → volume U = 0 →
      ∀ᵐ a ∂μ n, finitePointWindowCount (X n a c) U = 0)
    (hVar : ∀ k m : ℕ, 0 < m → ∀ ε > 0, ∀ᶠ n in atTop, ∀ S : Set (C → Fin (m*m) → ℕ),
      |((μ n).map (fun a c i ↦ finitePointWindowCount (X n a c) (diskGridCell k m i))).real S -
        (PlanarPoissonSample.law.map (fun q (_ : C) ↦ PlanarPoissonSample.diskGridCount k m q)).real S| ≤ ε) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∃ P : Measure ((PlanarPoissonSample.State × ℝ) × (∀ n,Ω n)),
        P.map Prod.fst = PlanarPoissonSample.law.prod openUnitUniform ∧
          (∀ n, P.map (fun p ↦ p.2 n) = μ n) ∧
          ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ c,
            let k := d n + 1
            let U := ball (0:ℂ) (k:ℝ)
            MatchesWithin ((1/2:ℝ)^(d n))
              (windowState U (X n (p.2 n) c)) (boundedWindowState k U p.1.1) := by
  let k (j : ℕ) := j+1
  let U (j : ℕ) := ball (0:ℂ) (k j:ℝ)
  let r (j : ℕ) := (1/2:ℝ)^j
  choose m hm hMesh using fun j ↦ exists_diskGridResolution (k j) (show 0 < r j by unfold r; positivity)
  let I (j : ℕ) := Fin (m j*m j)
  let B (j : ℕ) := diskGridCell (k j) (m j)
  let f (j n : ℕ) (a : Ω n) (c : C) (i : I j) := finitePointWindowCount (X n a c) (B j i)
  let g (j : ℕ) (q : PlanarPoissonSample.State) (_ : C) := PlanarPoissonSample.diskGridCount (k j) (m j) q
  have hB (j : ℕ) (i : I j) : MeasurableSet (B j i) := measurableSet_diskGridCell _ _ _
  have hSub (j : ℕ) (i : I j) : B j i ⊆ U j := diskGridCell_subset_ball _ _ _
  have hf (j n : ℕ) : Measurable (f j n) :=
    Measurable.of_eval fun c ↦ Measurable.of_eval fun i ↦ FinitePlanarPoisson.measurable_finitePointWindowCount (hX n c) (hB j i)
  have hg (j : ℕ) : Measurable (g j) :=
    Measurable.of_eval fun _ ↦ PlanarPoissonSample.measurable_diskGridCount _ _
  obtain ⟨d,hd,P,hP,hMarg,hEq⟩ := exists_fullSequenceCommonUniformLabelCoupling
    μ PlanarPoissonSample.law f g hf hg (fun j ↦ hVar (k j) (m j) (hm j))
  refine ⟨d,hd,P,hP,hMarg,?_⟩
  have hQ (j : ℕ) : MeasurableSet (⋃ i,B j i) := MeasurableSet.iUnion (hB j)
  have hCover (j : ℕ) : (⋃ i,B j i) =ᵐ[(volume:Measure ℂ)] U j :=
    iUnion_diskGridCell_ae_eq_ball (k j) (hm j)
  have hAvoid (n : ℕ) (c : C) :
      ∀ᵐ a ∂μ n, finitePointWindowCount (X n a c) (U (d n) \ ⋃ i,B (d n) i) = 0 :=
    hNull n c _ (measurableSet_ball.diff (hQ (d n))) (ae_eq_set.mp (hCover (d n))).2
  let p (n : ℕ) (a : Ω n) (c : C) := windowState (U (d n)) (X n a c)
  let q (j : ℕ) (y : PlanarPoissonSample.State) := boundedWindowState (k j) (U j) y
  have hSource : ∀ᵐ a ∂P, ∀ n c, ∀ i ∈ Finset.range (p n (a.2 n) c).1,
      ∃ l,(p n (a.2 n) c).2 i ∈ B (d n) l := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro c
    exact ae_of_ae_map ((measurable_pi_apply n).comp measurable_snd).aemeasurable
      ((hMarg n).symm ▸ ae_windowState_marks_covered_of_count_zero _ (fun a ↦ X n a c) measurableSet_ball
        (hQ (d n)) (hAvoid n c))
  have hPtarget : P.map (fun a ↦ a.1.1) = PlanarPoissonSample.law := by
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hP,Measure.map_fst_prod,measure_univ,one_smul]
  have hTargetLaw : ∀ᵐ y ∂PlanarPoissonSample.law, ∀ j,
      ∀ i ∈ Finset.range (q j y).1, ∃ l,(q j y).2 i ∈ B j l :=
    ae_all_iff.mpr fun j ↦ PlanarPoissonSample.ae_boundedWindowState_marks_covered (k j)
      measurableSet_ball Subset.rfl (hQ j) (hCover j)
  have hTarget : ∀ᵐ a ∂P, ∀ j, ∀ i ∈ Finset.range (q j a.1.1).1, ∃ l,(q j a.1.1).2 i ∈ B j l :=
    ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable (hPtarget.symm ▸ hTargetLaw)
  filter_upwards [hEq,hSource,hTarget] with a ha hSrc hTar
  filter_upwards [ha] with n he c
  have hCountEq : PlanarVagueMeasure.borelWindowCountVector (B (d n))
      (FinitePlanarPoisson.configuration (p n (a.2 n) c)) =
    PlanarVagueMeasure.borelWindowCountVector (B (d n)) (FinitePlanarPoisson.configuration (q (d n) a.1.1)) := by
    change PlanarVagueMeasure.borelWindowCountVector (B (d n))
      (FinitePlanarPoisson.configuration (windowState (U (d n)) (X n (a.2 n) c))) = _
    rw [borelWindowCountVector_windowState (hB (d n)) measurableSet_ball (hSub (d n))]
    exact congrFun he c
  exact matchesWithin_of_equal_borelWindowCountVectors (p n (a.2 n) c) (q (d n) a.1.1) (hB (d n))
    (pairwise_disjoint_diskGridCell _ _) (hSrc n c) (hTar (d n)) hCountEq
    (fun _ _ _ hu hv ↦ (norm_sub_le_of_mem_diskGridCell hu hv).trans (hMesh (d n)))

end NHBandPoisson
