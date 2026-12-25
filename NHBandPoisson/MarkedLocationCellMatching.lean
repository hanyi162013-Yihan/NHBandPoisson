module

public import NHBandPoisson.MarkedLocationWindowLabels
public import NHBandPoisson.FinitePointCellMatching

/-! Equal marked rectangle counts give a bijection between actual
matrix eigenline labels and active Poisson labels. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped Classical

namespace NHBandPoisson

def MarkedWindowMatchesWithin {W L : ℕ} (r : ℝ) (k : ℕ) (B : Set ℂ)
    (maximizer b : Bool) (s : ℝ) (z : ℂ) (a : BandMatrix W L) (x : MarkedPoissonSample.State) : Prop :=
  ∃ e : SpectralWindowLabels (periodicLocationPoints maximizer b s z a) B≃
      SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B,
    ∀ i,dist (spectralWindowPoint i) (spectralWindowPoint (e i))≤r

theorem markedWindowMatchesWithin_of_equal_cell_counts {W L : ℕ}
    (maximizer b : Bool) (s : ℝ) (z : ℂ) (a : BandMatrix W L) (x : MarkedPoissonSample.State)
    {B : Set ℂ} {k : ℕ} (hB : B⊆ball (0:ℂ) k) {I J : Type*}
    (S : I→Set ℂ) (T : J→Set ℝ)
    (hS : ∀ i,MeasurableSet (S i)) (hT : ∀ j,MeasurableSet (T j))
    (hSub : ∀ i,S i⊆B) (hCover : B⊆⋃ i,S i) (hCoverT : Icc (0:ℝ) 1⊆⋃ j,T j)
    (hDis : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hDisT : Pairwise (fun i j ↦ Disjoint (T i) (T j)))
    {r : ℝ} (hDiam : ∀ i w v,w∈S i → v∈S i → dist w v≤r)
    (hDiamT : ∀ j t u,t∈T j → u∈T j → dist t u≤r)
    (hMarks : ∀ m j,((x m).2 j).2∈Icc (0:ℝ) 1)
    (hCounts : ∀ i j,
      markedVagueCount (orientedSpectralWindow b (S i) (T j)) (periodicLocationObservation maximizer s z a)=
        markedVagueCount (orientedSpectralWindow b (S i) (T j)) (MarkedPoissonSample.configuration x)) :
    MarkedWindowMatchesWithin r k B maximizer b s z a x := by
  classical
  let A := SpectralWindowLabels (periodicLocationPoints maximizer b s z a) B
  let P := SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B
  letI : Fintype A := inferInstanceAs (Fintype (SpectralWindowLabels (periodicLocationPoints maximizer b s z a) B))
  letI : Fintype P := inferInstanceAs (Fintype (SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B))
  let u (i : A) := spectralWindowPoint i
  let v (j : P) := spectralWindowPoint j
  let C (j : I×J) := S j.1×ˢT j.2
  have hC : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    have h₁ : i.1=j.1 := by
      by_contra h
      exact Set.disjoint_left.mp (hDis h) hi.1 hj.1
    have h₂ : i.2=j.2 := by
      by_contra h
      exact Set.disjoint_left.mp (hDisT h) hi.2 hj.2
    exact hij (Prod.ext h₁ h₂)
  have hU (i : A) : ∃ j,u i∈C j := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover i.property)
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hCoverT (periodicLocationPoints_mem_unitInterval maximizer b s z a i.val))
    exact ⟨(j,l),⟨hj,hl⟩⟩
  have hV (i : P) : ∃ j,v i∈C j := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover i.property)
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hCoverT (hMarks i.val.1.val i.val.2.val))
    exact ⟨(j,l),⟨hj,hl⟩⟩
  have hCard (j : I×J) : Fintype.card {i : A // u i∈C j}=Fintype.card {i : P // v i∈C j} := by
    exact (markedVagueCount_periodicLocationWindow_eq_card maximizer b s z a (hS j.1) (hSub j.1) (hT j.2)).symm.trans
      ((hCounts j.1 j.2).trans
        (MarkedPoissonSample.markedVagueCount_poissonLocationWindow_eq_card k x (hS j.1) (hSub j.1) hB b (hT j.2)))
  obtain ⟨e,he⟩ := exists_equiv_of_equal_cell_card u v hC hU hV (fun j ↦ by
    convert hCard j using 1 <;>
      exact congrArg (fun f : Fintype _ ↦ @Fintype.card _ f) (Subsingleton.elim _ _))
  refine ⟨e,fun i ↦ ?_⟩
  obtain ⟨j,hu,hv⟩ := he i
  change dist (u i) (v (e i))≤r
  rw [Prod.dist_eq,max_le_iff]
  exact ⟨hDiam j.1 _ _ hu.1 hv.1,hDiamT j.2 _ _ hu.2 hv.2⟩

end NHBandPoisson
