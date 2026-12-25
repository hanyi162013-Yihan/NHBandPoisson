module

public import NHBandPoisson.ProportionalPartitionCountDisagreement
public import NHBandPoisson.PoissonMultiViewMatching
public import NHBandPoisson.BandWindowConfiguration

/-! A bounded Borel window admits an arbitrarily small spatial matching
between each parent and the union of its actual subpath spectra. The
probability is taken on the original periodic matrix law. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem OpenPathPartition.finitePointWindowCount_unfoldedRingLeaves
    {W L : ℕ} (P : OpenPathPartition L) (A : BandMatrix W L) (s : ℝ) (z : ℂ)
    {I : Type*} [Fintype I] (B : I → Set ℂ) (i : I) :
    finitePointWindowCount (P.unfoldedRingLeafEigenvalues s z A) (B i)=
      P.unfoldedRingLeafWindowCountVector s z B A i := by
  classical
  rw [finitePointWindowCount,Finset.card_filter,Fintype.sum_sigma,unfoldedRingLeafWindowCountVector]
  apply Finset.sum_congr rfl
  intro l _
  rw [scaledBandWindowCount_eq_sum]
  rfl

theorem matchesWithin_windowStates_of_windowCellCounts
    {J K I : Type*} [Fintype J] [Fintype K] {U : Set ℂ} (hU : MeasurableSet U)
    {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hA : MeasurableSet (⋃ i,B i))
    (hSub : ∀ i,B i⊆U) (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (x : J → ℂ) (y : K → ℂ)
    (hx : finitePointWindowCount x (U \ ⋃ i,B i)=0) (hy : finitePointWindowCount y (U \ ⋃ i,B i)=0)
    (hEq : ∀ i,finitePointWindowCount x (B i)=finitePointWindowCount y (B i))
    {r : ℝ} (hDiam : ∀ i a b,a∈B i → b∈B i → ‖a-b‖≤r) :
    MatchesWithin r (windowState U x) (windowState U y) := by
  refine matchesWithin_of_equal_borelWindowCountVectors _ _ hB hDis
    (windowState_marks_covered_of_count_zero x hU hA hx)
    (windowState_marks_covered_of_count_zero y hU hA hy) ?_ hDiam
  rw [borelWindowCountVector_windowState hB hU hSub,borelWindowCountVector_windowState hB hU hSub]
  exact funext hEq

def ringOpenPartitionWindowMatchingFailure {W L : ℕ} (P : OpenPathPartition L)
    (s : ℝ) (z : ℂ) (U : Set ℂ) (r : ℝ) : ℝ :=
  (matrixLaw W L).real {A |
    let f := windowState U (P.unfoldedRingLeafEigenvalues s z A)
    let g := windowState U (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))
    let h := windowState U (fun j ↦ (s:ℂ)*(orderedEigenvalues (cutPeriodicWrap A) j-z))
    ¬(MatchesWithin r g f ∧ MatchesWithin r h f)}

theorem measurableSet_ringOpenPartitionWindowMatchingFailure {W L : ℕ} (P : OpenPathPartition L)
    (s : ℝ) (z : ℂ) {U : Set ℂ} (hU : MeasurableSet U) (r : ℝ) :
    MeasurableSet {A : BandMatrix W L |
      let f := windowState U (P.unfoldedRingLeafEigenvalues s z A)
      let g := windowState U (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))
      let h := windowState U (fun j ↦ (s:ℂ)*(orderedEigenvalues (cutPeriodicWrap A) j-z))
      ¬(MatchesWithin r g f ∧ MatchesWithin r h f)} := by
  have hf := (measurable_windowState hU).comp (P.measurable_unfoldedRingLeafEigenvalues (W:=W) s z)
  have hg := (measurable_windowState hU).comp (measurable_unfoldedRingEigenvalues (W:=W) (ℓ:=L) s z)
  have hh := hg.comp (measurePreserving_cutPeriodicWrap W L).measurable
  exact (((hg.prodMk hf) (measurableSet_matchesWithin r)).inter
    ((hh.prodMk hf) (measurableSet_matchesWithin r))).compl

set_option maxHeartbeats 2400000 in
theorem tendsto_ringOpenPartitionWindowMatchingFailure_zero
    {I : Type*} [Fintype I]
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (P : ∀ n,OpenPathPartition (L n))
    (e : ∀ n,I ≃ (P n).Leaf) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (p : I → Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    {r : ℝ} (hr : 0<r) :
    Tendsto (fun n ↦ ringOpenPartitionWindowMatchingFailure (W:=W n) (P n)
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n) U r) atTop (𝓝 0) := by
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  obtain ⟨R,_,hR⟩ := hUb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have hUk : U⊆ball (0:ℂ) (k:ℝ) := hR.trans (ball_subset_ball hk.le)
  obtain ⟨m,hm,hMesh⟩ := exists_diskGridResolution k hr
  let C := diskGridCell k m
  let B (i : Fin (m*m)) := U∩C i
  have hB i : MeasurableSet (B i) := hU.inter (measurableSet_diskGridCell _ _ _)
  have hA : MeasurableSet (⋃ i,B i) := MeasurableSet.iUnion hB
  have hSub i : B i ⊆ U := inter_subset_left
  have hDis : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j hij
    exact (pairwise_disjoint_diskGridCell k m hij).mono inter_subset_right inter_subset_right
  have hDiam i a b (ha : a∈B i) (hb : b∈B i) : ‖a-b‖≤r :=
    (norm_sub_le_of_mem_diskGridCell ha.2 hb.2).trans hMesh
  let E := U \ ⋃ i,B i
  have hE : MeasurableSet E := hU.diff hA
  have hNull : volume E=0 := by
    have hCover := (ae_eq_set.mp (iUnion_diskGridCell_ae_eq_ball k hm)).2
    apply measure_mono_null _ hCover
    intro a ha
    refine ⟨hUk ha.1,?_⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ha.2 (mem_iUnion.mpr ⟨i,ha.1,hi⟩)
  let D : Option (Fin (m*m)) → Set ℂ := fun i ↦ i.elim E B
  have hD : ∀ i,MeasurableSet (D i) := fun i ↦ i.rec hE hB
  have hDb : ∀ i,Bornology.IsBounded (D i) :=
    fun i ↦ i.rec (hUb.subset sdiff_subset) (fun j ↦ hUb.subset (hSub j))
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  have hW₀ n : 0<W n := hW n
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ n : 0<((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)
  have hν₀ n : 0<bulkMeanDensityLimit (W n) (z n) := hc.trans_le (hν _ (hW n) _ (hz n))
  have hs n : 0<s n := Real.sqrt_pos_of_pos (mul_pos (hN₀ n) (hν₀ n))
  have hSN n : c*((W n*L n:ℕ):ℝ)≤(s n)^2 := by
    dsimp only [s]
    rw [Real.sq_sqrt (mul_nonneg (hN₀ n).le (hν₀ n).le),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν _ (hW n) _ (hz n)) (hN₀ n).le
  have hRing := tendsto_ringPartitionWindowDisagreement_zero hLower hδ hδ' W L P e hW hL hN hScale
    p hP z hz hD hDb
  have hOpen := tendsto_cutPairWindowDisagreement_zero hδ hδ' hc W L s z hz hs hSN hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale) hD hDb
  have hErr := hRing.add hOpen
  rw [zero_add] at hErr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hErr
  apply Eventually.of_forall
  intro n
  let μ := matrixLaw (W n) (L n)
  let T := {A : BandMatrix (W n) (L n) | ∃ i,scaledBandWindowCount (s n) (z n) (D i) A≠
    (P n).unfoldedRingLeafWindowCountVector (s n) (z n) D A i}
  let V := {A : BandMatrix (W n) (L n) | ∃ i,scaledBandWindowCount (s n) (z n) (D i) A≠
    scaledBandWindowCount (s n) (z n) (D i) (cutPeriodicWrap A)}
  let F := {A : BandMatrix (W n) (L n) |
    let f := windowState U ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A)
    let g := windowState U (fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n))
    let h := windowState U (fun j ↦ (s n:ℂ)*(orderedEigenvalues (cutPeriodicWrap A) j-z n))
    ¬(MatchesWithin r g f ∧ MatchesWithin r h f)}
  change μ.real F ≤ μ.real T+μ.real V
  have hGood : ∀ᵐ A ∂μ,A∈F → A∈T∪V := by
    filter_upwards [ae_scaledRingWindowCount_eq_zero_of_null (hW₀ n) (hL₀ n) (hs n) (z n) hE hNull] with A hZero
    intro hFail
    by_contra hOutside
    have hT i : scaledBandWindowCount (s n) (z n) (D i) A =
        (P n).unfoldedRingLeafWindowCountVector (s n) (z n) D A i := by
      by_contra h
      exact hOutside (Or.inl ⟨i,h⟩)
    have hV i : scaledBandWindowCount (s n) (z n) (D i) A =
        scaledBandWindowCount (s n) (z n) (D i) (cutPeriodicWrap A) := by
      by_contra h
      exact hOutside (Or.inr ⟨i,h⟩)
    let x j := (s n:ℂ)*(orderedEigenvalues A j-z n)
    let y j := (s n:ℂ)*(orderedEigenvalues (cutPeriodicWrap A) j-z n)
    let f := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
    have hX (i : Option (Fin (m*m))) :
        finitePointWindowCount x (D i)=finitePointWindowCount f (D i) := by
      rw [(P n).finitePointWindowCount_unfoldedRingLeaves A (s n) (z n) D i]
      exact hT i
    have hY (i : Option (Fin (m*m))) :
        finitePointWindowCount y (D i)=finitePointWindowCount f (D i) :=
      (hV i).symm.trans (hX i)
    have hx : finitePointWindowCount x E=0 := hZero
    have hf : finitePointWindowCount f E=0 := (hX none).symm.trans hx
    have hy : finitePointWindowCount y E=0 := (hY none).trans hf
    exact hFail ⟨matchesWithin_windowStates_of_windowCellCounts hU hB hA hSub hDis x f hx hf
      (fun i ↦ hX (some i)) hDiam,
      matchesWithin_windowStates_of_windowCellCounts hU hB hA hSub hDis y f hy hf (fun i ↦ hY (some i)) hDiam⟩
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hGood)).trans (measureReal_union_le T V)

universe u

def BulkProportionalPartitionActualMatching : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          ∀ (U : Set ℂ),MeasurableSet U → Bornology.IsBounded U → ∀ r : ℝ,0<r →
            Tendsto (fun n ↦ ringOpenPartitionWindowMatchingFailure (W:=W n) (P n)
              (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n) U r) atTop (𝓝 0)

theorem bulkProportionalPartitionActualMatching_of_densityLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkProportionalPartitionActualMatching.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e p hp z hz U hU hUb r hr
  exact tendsto_ringOpenPartitionWindowMatchingFailure_zero hLower hδ hδ' W L P e hW hL hN hScale
    p hp z hz hU hUb hr

end NHBandPoisson
