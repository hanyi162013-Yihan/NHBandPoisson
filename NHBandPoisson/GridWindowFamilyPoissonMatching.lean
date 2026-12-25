module

public import NHBandPoisson.WindowStateCellCoverage
public import NHBandPoisson.GridInsideBorelWindow
public import NHBandPoisson.BandWindowConfiguration

/-! Match all windows of a finite family on one coupling to the
full planar Poisson sample. The same Poisson points are used
where windows overlap. -/

@[expose] public section

open MeasureTheory Metric Set Filter

namespace NHBandPoisson

open FinitePlanarPoisson (windowState MatchesWithin)
open PlanarPoissonSample (boundedWindowState)

def FullPlanarWindowFamilyPoissonMatching {W L : ℕ} {I : Type*}
    (μ : Measure (BandMatrix W L)) (s : ℝ) (z : ℂ) (U : I → Set ℂ) (k : ℕ) (r ε : ℝ) : Prop :=
  ∃ γ : Measure (BandMatrix W L × PlanarPoissonSample.State),
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = PlanarPoissonSample.law ∧
      1 - ε ≤ γ.real {p | ∀ i, MatchesWithin r
        (windowState (U i) (fun j ↦ (s:ℂ)*(orderedEigenvalues p.1 j-z))) (boundedWindowState k (U i) p.2)}

theorem FullPlanarWindowFamilyPoissonMatching.mono {W L : ℕ} {I : Type*}
    {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ] {s : ℝ} {z : ℂ}
    {U : I → Set ℂ} {k : ℕ} {r r' ε ε' : ℝ}
    (h : FullPlanarWindowFamilyPoissonMatching μ s z U k r ε)
    (hr : r ≤ r') (hε : ε ≤ ε') :
    FullPlanarWindowFamilyPoissonMatching μ s z U k r' ε' := by
  obtain ⟨γ,h₁,h₂,hProb⟩ := h
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).mp (h₁.symm ▸ inferInstanceAs (IsProbabilityMeasure μ))
  refine ⟨γ,h₁,h₂,(sub_le_sub_left hε 1).trans (hProb.trans (measureReal_mono ?_))⟩
  intro p hp i
  obtain ⟨e,he⟩ := hp i
  exact ⟨e,fun j ↦ (he j).trans hr⟩

set_option maxHeartbeats 2300000 in
theorem fullPlanarWindowFamilyPoissonMatching_of_jointGridCounts
    {W L : ℕ} {I : Type*} [Fintype I] (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) {R : ℝ} (hR : 0≤R) {m : ℕ} (hm : 0<m)
    {U : I → Set ℂ} (hU : ∀ i,MeasurableSet (U i))
    (hUR : ∀ i,U i⊆planarRectangle (-R) R (-R) R) (k : ℕ) (hUk : ∀ i,U i⊆ball (0:ℂ) k)
    (hNull : ∀ B : Set ℂ,MeasurableSet B → volume B=0 → ∀ᵐ A ∂μ,scaledBandWindowCount s z B A=0)
    {ε : ℝ} (hVar : ∀ S : Set ((I × (Fin m × Fin m)) → ℕ),
      |(scaledBandWindowCountVectorLaw μ s z
          (fun a : I × (Fin m × Fin m) ↦ U a.1 ∩ planarGridCell R m a.2)).real S -
        (PlanarPoissonSample.borelWindowCountVectorLaw
          (fun a : I × (Fin m × Fin m) ↦ U a.1 ∩ planarGridCell R m a.2)).real S|≤ε) :
    FullPlanarWindowFamilyPoissonMatching μ s z U k (4*R/(m:ℝ)) ε := by
  classical
  let J := Fin m × Fin m
  let P (i : I) (j : J) := U i ∩ planarGridCell R m j
  let B (ij : I × J) := P ij.1 ij.2
  let x (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let f (A : BandMatrix W L) (ij : I × J) := scaledBandWindowCount s z (B ij) A
  let g (y : PlanarPoissonSample.State) (ij : I × J) := ⌊(PlanarPoissonSample.atoms y (B ij)).toReal⌋₊
  have hP i j : MeasurableSet (P i j) := (hU i).inter (measurableSet_planarGridCell R m j)
  have hB (ij : I × J) : MeasurableSet (B ij) := hP ij.1 ij.2
  have hf : Measurable f := measurable_scaledBandWindowCountVector s z hB
  have hg : Measurable g := PlanarPoissonSample.measurable_borelWindowCountVector hB
  let T := Fintype.piFinset fun _ : I × J ↦ Finset.range (Fintype.card (Site W L)+1)
  have hRange (A : BandMatrix W L) : f A ∈ T := by
    apply Fintype.mem_piFinset.mpr
    intro ij
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    change finitePointWindowCount (x A) (B ij) ≤ _
    simpa only [Fintype.card_fin] using finitePointWindowCount_le_card (x A) (B ij)
  let p (A : BandMatrix W L) (i : I) := windowState (U i) (x A)
  let q (y : PlanarPoissonSample.State) (i : I) := boundedWindowState k (U i) y
  have hQ (i : I) : MeasurableSet (⋃ j,P i j) := MeasurableSet.iUnion (hP i)
  have hCover (i : I) : (⋃ j,P i j)=ᵐ[(volume:Measure ℂ)] U i :=
    iUnion_inter_planarGridCell_ae_eq hR hm (hUR i)
  have hSource : ∀ᵐ A ∂μ,∀ i j, j∈Finset.range (p A i).1 → ∃ l,(p A i).2 j∈P i l := by
    rw [ae_all_iff]
    intro i
    exact ae_windowState_marks_covered_of_count_zero μ x (hU i) (hQ i)
      (hNull _ ((hU i).diff (hQ i)) (ae_eq_set.mp (hCover i)).2)
  have hPoi : ∀ᵐ y ∂PlanarPoissonSample.law,∀ i j, j∈Finset.range (q y i).1 → ∃ l,(q y i).2 j∈P i l := by
    rw [ae_all_iff]
    intro i
    exact PlanarPoissonSample.ae_boundedWindowState_marks_covered k (hU i) (hUk i) (hQ i) (hCover i)
  let E := {a : BandMatrix W L × PlanarPoissonSample.State | ∀ i,MatchesWithin (4*R/(m:ℝ)) (p a.1 i) (q a.2 i)}
  have hE : MeasurableSet E := by
    change MeasurableSet {a : BandMatrix W L × PlanarPoissonSample.State | ∀ i,
      MatchesWithin (4*R/(m:ℝ)) (p a.1 i) (q a.2 i)}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact ((((FinitePlanarPoisson.measurable_windowState (hU i)).comp
        (measurable_unfoldedRingEigenvalues s z)).comp measurable_fst).prodMk
      ((PlanarPoissonSample.measurable_boundedWindowState k (hU i)).comp measurable_snd))
      (FinitePlanarPoisson.measurableSet_matchesWithin _)
  refine exists_measureCoupling_of_finset_labels_for_event hf hg T hRange (fun S _ ↦ hVar S)
    hSource hPoi hE ?_
  intro A y hA hy he i
  have hDis : Pairwise fun j l ↦ Disjoint (P i j) (P i l) := fun _ _ hjl ↦
    (pairwise_disjoint_planarGridCell hR m hjl).mono inter_subset_right inter_subset_right
  have hCounts : PlanarVagueMeasure.borelWindowCountVector (P i) (FinitePlanarPoisson.configuration (p A i)) =
    PlanarVagueMeasure.borelWindowCountVector (P i) (FinitePlanarPoisson.configuration (q y i)) := by
    funext j
    change PlanarVagueMeasure.borelWindowCountVector (P i)
      (FinitePlanarPoisson.configuration (windowState (U i) (x A))) j=_
    rw [borelWindowCountVector_windowState (hP i) (hU i) (fun _ ↦ inter_subset_left)]
    change f A (i,j) = _
    rw [congrFun he (i,j)]
    change _ = PlanarVagueMeasure.borelWindowCountVector (P i)
      (FinitePlanarPoisson.configuration (boundedWindowState k (U i) y)) j
    rw [PlanarPoissonSample.configuration_boundedWindowState k (hU i) (hUk i)]
    change ⌊(PlanarPoissonSample.atoms y (P i j)).toReal⌋₊ =
      ⌊(((PlanarPoissonSample.atoms y).restrict (U i)) (P i j)).toReal⌋₊
    rw [Measure.restrict_apply (hP i j),inter_eq_left.mpr inter_subset_left]
  refine matchesWithin_of_equal_borelWindowCountVectors (p A i) (q y i) (hP i) hDis
    (hA i) (hy i) hCounts ?_
  intro j u v hu hv
  let a := planarGridCenter R m j
  calc
    ‖u-v‖ = ‖(u-a)-(v-a)‖ := by congr 1; ring
    _ ≤ ‖u-a‖+‖v-a‖ := norm_sub_le _ _
    _ ≤ 2*R/(m:ℝ)+2*R/(m:ℝ) :=
      add_le_add (norm_sub_planarGridCenter_le hu.2) (norm_sub_planarGridCenter_le hv.2)
    _ = _ := by ring

end NHBandPoisson
