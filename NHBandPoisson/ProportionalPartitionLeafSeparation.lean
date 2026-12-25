module

public import NHBandPoisson.ProportionalPartitionActualMatching
public import NHBandPoisson.PoissonWindowRareEventMass
public import NHBandPoisson.PoissonCountPowerTail
public import NHBandPoisson.SeparatedCompactWindowCells

/-! In a bounded unfolded window, distinct cut-path eigenvalues can
be separated by a positive distance with arbitrarily high probability. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Filter Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

theorem one_le_finitePointWindowCount_of_mem {J : Type*} [Fintype J]
    (x : J→ℂ) {U : Set ℂ} {i : J} (hi : x i∈U) : 1≤finitePointWindowCount x U := by
  classical
  unfold finitePointWindowCount
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

theorem two_le_finitePointWindowCount_of_mem {J : Type*} [Fintype J]
    (x : J→ℂ) {U : Set ℂ} {i j : J} (hij : i≠j) (hi : x i∈U) (hj : x j∈U) :
    2≤finitePointWindowCount x U := by
  classical
  have hSub : ({i,j}:Finset J)⊆Finset.univ.filter (fun k ↦ x k∈U) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  have h := Finset.card_le_card hSub
  rwa [Finset.card_pair hij] at h

def unfoldedRingLeafSeparationFailure {W L : ℕ} (P : OpenPathPartition L)
    (s : ℝ) (z : ℂ) (U : Set ℂ) (r : ℝ) : Set (BandMatrix W L) :=
  {A | let x := P.unfoldedRingLeafEigenvalues s z A
    ∃ i j,i≠j ∧ x i∈U ∧ x j∈U ∧ dist (x i) (x j)≤r}

theorem tendsto_scaledBandWindowCount_tail_of_borel_variation
    (hCounts : BulkPoissonBorelWindowCountVariationLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) (k : ℕ) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A | k≤scaledBandWindowCount (s n) (z n) B A})
      atTop (𝓝 ((poissonMeasure (volume B).toNNReal).real {j | k≤j})) := by
  intro s
  let S := {j : ℕ | k≤j}
  have h := tendstoUniformly_scaledBandWindowCount_of_borel_variation matrixLaw bulkMeanDensityLimit hCounts
    hδ hδ' W L hW hL hN hScale z hz hB hBb
  have hMap n : ((matrixLaw (W n) (L n)).map (scaledBandWindowCount (s n) (z n) B)).real S=
      (matrixLaw (W n) (L n)).real {A | k≤scaledBandWindowCount (s n) (z n) B A} := by
    rw [measureReal_def,Measure.map_apply (measurable_scaledBandWindowCount _ _ hB) MeasurableSet.of_discrete]
    rfl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn
  rw [← hMap n,dist_comm]
  exact hn S

set_option maxHeartbeats 2400000 in
theorem exists_eventually_unfoldedRingLeaves_separated
    {I : Type*} [Fintype I]
    (hCounts : BulkPoissonBorelWindowCountVariationLimit matrixLaw bulkMeanDensityLimit)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf)
    (p : I→Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) {ε : ℝ} (hε : 0<ε) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r>0,∀ᶠ n in atTop,
      (matrixLaw (W n) (L n)).real (unfoldedRingLeafSeparationFailure (P n) (s n) (z n) U r)<ε := by
  intro s
  let v := volume.real U
  let a := ε/(4*(v+1))
  have hv : 0≤v := measureReal_nonneg
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨m,K,hK,hKU,hDis,hArea,hRem,r,hr,hDist⟩ :=
    exists_separated_compactWindowCells U hU hUb ha (show 0<ε/4 by positivity)
  let E := U\⋃ i,K i
  let D : Option (Fin m)→Set ℂ := fun i ↦ i.elim E K
  let μ n := matrixLaw (W n) (L n)
  let F n := {A : BandMatrix (W n) (L n) | ∃ i,scaledBandWindowCount (s n) (z n) (D i) A≠
    (P n).unfoldedRingLeafWindowCountVector (s n) (z n) D A i}
  let k : Option (Fin m)→ℕ := fun i ↦ i.elim 1 (fun _ ↦ 2)
  let T n (i : Option (Fin m)) := {A : BandMatrix (W n) (L n) |
    k i≤scaledBandWindowCount (s n) (z n) (D i) A}
  let q (i : Option (Fin m)) := (poissonMeasure (volume (D i)).toNNReal).real {j | k i≤j}
  have hD i : MeasurableSet (D i) :=
    i.rec (hU.diff (MeasurableSet.iUnion fun i ↦ (hK i).measurableSet)) (fun j ↦ (hK j).measurableSet)
  have hDb i : Bornology.IsBounded (D i) :=
    i.rec (hUb.subset sdiff_subset) (fun j ↦ hUb.subset (hKU j))
  have hF : Tendsto (fun n ↦ (μ n).real (F n)) atTop (𝓝 0) :=
    tendsto_ringPartitionWindowDisagreement_zero hLower hδ hδ' W L P e hW hL hN hScale
      p hP z hz hD hDb
  have hT i : Tendsto (fun n ↦ (μ n).real (T n i)) atTop (𝓝 (q i)) :=
    tendsto_scaledBandWindowCount_tail_of_borel_variation hCounts hδ hδ' W L hW hL hN hScale
      z hz (hD i) (hDb i) (k i)
  have hErr : Tendsto (fun n ↦ (μ n).real (F n)+∑ i,(μ n).real (T n i)) atTop (𝓝 (∑ i,q i)) := by
    simpa only [zero_add] using hF.add (tendsto_finsetSum Finset.univ (fun i _ ↦ hT i))
  have hTail i : q i≤(volume.real (D i))^(k i) :=
    poissonMeasure_real_atLeast_le_pow _ _
  have hTotal : (∑ i,volume.real (K i))≤v := by
    refine (measureReal_iUnion_fintype (μ:=volume) hDis (fun i ↦ (hK i).measurableSet)
      (fun i ↦ (hK i).measure_lt_top.ne)).ge.trans ?_
    exact measureReal_mono (iUnion_subset hKU) (FinitePlanarPoisson.boundedWindow_volume_lt_top hUb).ne
  have hSmall : (∑ i,q i)<ε := by
    rw [Fintype.sum_option]
    calc
      _≤ε/4+∑ i : Fin m,a*volume.real (K i) := by
        apply add_le_add
        · have h := hTail none
          change q none≤(volume.real E)^1 at h
          rw [pow_one] at h
          exact h.trans hRem
        · apply Finset.sum_le_sum
          intro i _
          exact (hTail (some i)).trans (by
            change (volume.real (K i))^2≤a*volume.real (K i)
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (hArea i) measureReal_nonneg)
      _≤ε/4+a*v := by rw [← Finset.mul_sum]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTotal ha.le)
      _<ε := by
        have h : a*(v+1)=ε/4 := by dsimp [a]; field_simp
        nlinarith only [h,hε,ha]
  refine ⟨r,hr,?_⟩
  filter_upwards [(tendsto_order.mp hErr).2 ε hSmall] with n hn
  have hSub : unfoldedRingLeafSeparationFailure (P n) (s n) (z n) U r⊆F n∪⋃ i,T n i := by
    intro A hBad
    by_contra hOut
    have hEq (i : Option (Fin m)) :
        finitePointWindowCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) (D i)=
          scaledBandWindowCount (s n) (z n) (D i) A := by
      rw [(P n).finitePointWindowCount_unfoldedRingLeaves A (s n) (z n) D i]
      by_contra h
      exact hOut (Or.inl ⟨i,Ne.symm h⟩)
    have hNo (i : Option (Fin m)) : ¬k i≤scaledBandWindowCount (s n) (z n) (D i) A :=
      fun h ↦ hOut (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    let x := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
    obtain ⟨i,j,hij,hi,hj,hClose⟩ := hBad
    have hCell {l : _} (hl : x l∈U) : ∃ u : Fin m,x l∈K u := by
      by_contra! nh
      have hE : x l∈D none := ⟨hl,fun h ↦ let ⟨u,hu⟩ := mem_iUnion.mp h; nh u hu⟩
      apply hNo none
      rw [← hEq none]
      exact one_le_finitePointWindowCount_of_mem x hE
    obtain ⟨a,ha⟩ := hCell hi
    obtain ⟨b,hb⟩ := hCell hj
    have hab : a=b := by
      by_contra h
      exact (not_lt_of_ge hClose) (hDist a b h _ ha _ hb)
    subst b
    apply hNo (some a)
    rw [← hEq (some a)]
    exact two_le_finitePointWindowCount_of_mem x hij ha hb
  refine lt_of_le_of_lt ((measureReal_mono hSub (measure_ne_top (μ n) _)).trans ?_) hn
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _))

end NHBandPoisson
