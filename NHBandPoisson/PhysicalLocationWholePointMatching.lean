module

public import NHBandPoisson.MarkedLocationCellMatching
public import NHBandPoisson.FiniteSmallContinuityCells

/-! The marked coupling matches actual finite-window eigenlines to
Poisson labels with eventually arbitrarily small displacement. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Function
open scoped Topology ENNReal

namespace NHBandPoisson

def BulkPeriodicWholeLocationPointMatching : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : ℕ→Set ℂ,(∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
        ∀ k : ℕ→ℕ,(∀ i,B i⊆ball (0:ℂ) (k i)) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          ∃ P : Measure (WholeLocationCouplingSpace W L),
            P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law ∧
              (∀ n,P.map (fun p ↦ p.2 n)=matrixLaw (W n) (L n)) ∧
              ∀ᵐ p ∂P,Tendsto (fun n ↦ periodicLocationPair (s n) (z n) (p.2 n))
                atTop (𝓝 (markedPoissonLocationPair p.1.1)) ∧
                ∀ i : ℕ,∀ r>0,∀ᶠ n in atTop,∀ maximizer b,
                  MarkedWindowMatchesWithin r (k i) (B i) maximizer b (s n) (z n) (p.2 n) p.1.1

set_option maxHeartbeats 1700000 in
theorem bulkPeriodicWholeLocationPointMatching_of_rectangleCoupling
    (hCoupling : BulkPeriodicWholeLocationRectangleCoupling) : BulkPeriodicWholeLocationPointMatching := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb k hK s
  let r (d : ℕ) := (1/2:ℝ)^d
  have hr d : 0<r d := by unfold r; positivity
  have hR : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hSpecCells (i d : ℕ) : ∃ m : ℕ,∃ S : Fin m→Set ℂ,
      (∀ j,MeasurableSet (S j)) ∧ (∀ j,volume (frontier (S j))=0) ∧
        Pairwise (Disjoint on S) ∧ closure (B i)⊆⋃ j,S j ∧
          ∀ j w v,w∈S j → v∈S j → dist w v≤r d :=
    exists_finite_smallContinuityCells volume (hBb i).isCompact_closure (hr d)
  have hMarkCells (d : ℕ) : ∃ m : ℕ,∃ T : Fin m→Set ℝ,
      (∀ j,MeasurableSet (T j)) ∧ (∀ j,uniformBlockLocationLaw (frontier (T j))=0) ∧
        Pairwise (Disjoint on T) ∧ Icc (0:ℝ) 1⊆⋃ j,T j ∧
          ∀ j w v,w∈T j → v∈T j → dist w v≤r d :=
    exists_finite_smallContinuityCells uniformBlockLocationLaw isCompact_Icc (hr d)
  choose mSpec S hSm hSf hSd hSc hSs using hSpecCells
  choose mMark T hTm hTf hTd hTc hTs using hMarkCells
  let C (i d : ℕ) (j : Fin (mSpec i d)) := B i∩S i d j
  have hCm i d j : MeasurableSet (C i d j) := (hB i).inter (hSm i d j)
  have hCb i d j : Bornology.IsBounded (C i d j) := (hBb i).subset inter_subset_left
  have hCc i d : B i⊆⋃ j,C i d j := by
    intro w hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hSc i d (subset_closure hw))
    exact mem_iUnion.mpr ⟨j,⟨hw,hj⟩⟩
  have hCd i d : Pairwise (Disjoint on C i d) :=
    fun j l hjl ↦ (hSd i d hjl).mono inter_subset_right inter_subset_right
  let I := Σ i : ℕ,Σ d : ℕ,Bool×Fin (mSpec i d)×Fin (mMark d)
  obtain ⟨e,he⟩ := exists_surjective_nat (Option I)
  let tags (n : ℕ) : Bool := match e n with
    | none => false
    | some j => j.2.2.1
  let spectral (n : ℕ) : Set ℂ := match e n with
    | none => ∅
    | some j => C j.1 j.2.1 j.2.2.2.1
  let location (n : ℕ) : Set ℝ := match e n with
    | none => ∅
    | some j => T j.2.1 j.2.2.2.2
  have hSpectralM n : MeasurableSet (spectral n) := by
    unfold spectral
    cases e n with
    | none => exact MeasurableSet.empty
    | some j => exact hCm _ _ _
  have hSpectralB n : Bornology.IsBounded (spectral n) := by
    unfold spectral
    cases e n with
    | none => exact Bornology.isBounded_empty
    | some j => exact hCb _ _ _
  have hLocationM n : MeasurableSet (location n) := by
    unfold location
    cases e n with
    | none => exact MeasurableSet.empty
    | some j => exact hTm _ _
  have hLocationF n : uniformBlockLocationLaw (frontier (location n))=0 := by
    unfold location
    cases e n with
    | none => simp
    | some j => exact hTf _ _
  obtain ⟨P,hPoisson,hMatrix,hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
    tags spectral location hSpectralM hSpectralB hLocationM hLocationF
  refine ⟨P,hPoisson,hMatrix,?_⟩
  have hProj : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hMarks := ae_of_ae_map hProj.aemeasurable (hPoisson.symm ▸ MarkedPoissonSample.ae_marks_mem_unitInterval)
  filter_upwards [hAS,hMarks] with p hp hMark
  refine ⟨hp.1,fun i ρ hρ ↦ ?_⟩
  obtain ⟨d,hd⟩ := (hR.eventually (gt_mem_nhds hρ)).exists
  have hCounts : ∀ᶠ n in atTop,∀ (b : Bool) (j : Fin (mSpec i d)) (l : Fin (mMark d)) (maximizer : Bool),
      markedVagueCount (orientedSpectralWindow b (C i d j) (T d l))
          (periodicLocationObservation maximizer (s n) (z n) (p.2 n))=
        markedVagueCount (orientedSpectralWindow b (C i d j) (T d l)) (MarkedPoissonSample.configuration p.1.1) := by
    apply eventually_all.mpr
    intro b
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro l
    obtain ⟨u,hu⟩ := he (some ⟨i,d,b,j,l⟩)
    simpa only [tags,spectral,location,hu] using hp.2 u
  filter_upwards [hCounts] with n hn
  intro maximizer b
  exact markedWindowMatchesWithin_of_equal_cell_counts maximizer b (s n) (z n) (p.2 n) p.1.1
    (hK i) (C i d) (T d) (hCm i d) (hTm d) (fun _ ↦ inter_subset_left) (hCc i d) (hTc d)
    (hCd i d) (hTd d)
    (fun j w v hw hv ↦ (hSs i d j w v hw.2 hv.2).trans hd.le)
    (fun j w v hw hv ↦ (hTs d j w v hw hv).trans hd.le) hMark (fun j l ↦ hn b j l maximizer)

end NHBandPoisson
