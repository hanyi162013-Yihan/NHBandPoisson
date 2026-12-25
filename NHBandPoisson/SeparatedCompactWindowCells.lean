module

public import NHBandPoisson.PoissonMultiViewMatching
public import NHBandPoisson.PlanarRegularWindowApproximation
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A bounded Borel observation window admits finitely many separated
compact cells of small area, leaving arbitrarily little area uncovered. -/

@[expose] public section

open MeasureTheory Metric Filter Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

theorem exists_pos_lt_dist_disjoint_compacts {I : Type*} [Finite I] {K : I → Set ℂ}
    (hK : ∀ i,IsCompact (K i)) (hDis : Pairwise (fun i j ↦ Disjoint (K i) (K j))) :
    ∃ r>0,∀ i j,i≠j → ∀ x∈K i,∀ y∈K j,r<dist x y := by
  have hPair (i j : I) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      i≠j → ∀ x∈K i,∀ y∈K j,r<dist x y := by
    by_cases hij : i=j
    · exact Eventually.of_forall (fun _ h ↦ (h hij).elim)
    · obtain ⟨a,ha,hDist⟩ := exists_pos_forall_lt_edist
        (hK i) (hK j).isClosed (hDis hij)
      have ha' : 0<(a:ℝ) := ha
      have hSmall : ∀ᶠ r in 𝓝[>] (0:ℝ),r<(a:ℝ) :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ha')
      filter_upwards [hSmall] with r hr _ x hx y hy
      have h := hDist x hx y hy
      have hreal := (ENNReal.toReal_lt_toReal (by simp) (edist_ne_top x y)).mpr h
      exact hr.trans (by simpa only [ENNReal.coe_toReal,dist_edist] using hreal)
  have hAll : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i j,i≠j → ∀ x∈K i,∀ y∈K j,r<dist x y :=
    eventually_all.mpr (fun i ↦ eventually_all.mpr (hPair i))
  have hPositive : ∀ᶠ r in 𝓝[>] (0:ℝ),0<r := self_mem_nhdsWithin
  exact (hPositive.and hAll).exists

set_option maxHeartbeats 1000000 in
theorem exists_separated_compactWindowCells (U : Set ℂ) (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) {a ε : ℝ} (ha : 0<a) (hε : 0<ε) :
    ∃ (m : ℕ) (K : Fin m→Set ℂ),
      (∀ i,IsCompact (K i)) ∧ (∀ i,K i⊆U) ∧ Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
      (∀ i,volume.real (K i)≤a) ∧ volume.real (U \ ⋃ i,K i)≤ε ∧
      ∃ r>0,∀ i j,i≠j → ∀ x∈K i,∀ y∈K j,r<dist x y := by
  obtain ⟨R,_,hUR⟩ := hUb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have hUk := hUR.trans (ball_subset_ball hk.le)
  let d := Real.sqrt (a/Real.pi)
  have hd : 0<d := by dsimp [d]; positivity
  have hdArea : Real.pi*d^2=a := by
    dsimp [d]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero]
  obtain ⟨m,hm,hMesh⟩ := exists_diskGridResolution k hd
  let S (i : Fin (m*m)) := U∩diskGridCell k m i
  have hSm i : MeasurableSet (S i) := hU.inter (measurableSet_diskGridCell k m i)
  have hUFin : volume U≠∞ := (FinitePlanarPoisson.boundedWindow_volume_lt_top hUb).ne
  let ξ := ε/((m*m:ℕ):ℝ)
  have hξ : 0<ξ := div_pos hε (by exact_mod_cast Nat.mul_pos hm hm)
  have hReg (i : Fin (m*m)) : ∃ K⊆S i,IsCompact K ∧ volume (S i\K)<ENNReal.ofReal ξ :=
    (hSm i).exists_isCompact_sdiff_lt (measure_ne_top_of_subset inter_subset_left hUFin)
      (ENNReal.ofReal_pos.mpr hξ).ne'
  choose K hKS hK hVol using hReg
  have hKU (i : Fin (m*m)) : K i⊆U := (hKS i).trans inter_subset_left
  have hDis : Pairwise (fun i j ↦ Disjoint (K i) (K j)) := fun i j hij ↦
    (pairwise_disjoint_diskGridCell k m hij).mono ((hKS i).trans inter_subset_right) ((hKS j).trans inter_subset_right)
  refine ⟨m*m,K,hK,hKU,hDis,?_,?_,exists_pos_lt_dist_disjoint_compacts hK hDis⟩
  · intro i
    rcases (K i).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simpa [h] using ha.le
    have hSub : K i⊆closedBall x d := by
      intro y hy
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le_of_mem_diskGridCell (hKS i hy).2 (hKS i hx).2).trans hMesh
    have hVol : volume.real (closedBall x d)=a := by
      rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hd.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
      exact hdArea
    exact (measureReal_mono hSub (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq hVol
  · let E := U\⋃ i,S i
    have hNull : volume E=0 := by
      have hc := (ae_eq_set.mp (iUnion_diskGridCell_ae_eq_ball k hm)).2
      apply measure_mono_null _ hc
      intro x hx
      refine ⟨hUk hx.1,?_⟩
      rintro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hx.2 (mem_iUnion.mpr ⟨i,hx.1,hi⟩)
    have hSub : (U\⋃ i,K i)⊆E∪⋃ i,S i\K i := by
      intro x hx
      by_cases he : x∈E
      · exact Or.inl he
      · right
        have hu : x∈⋃ i,S i := by by_contra hu; exact he ⟨hx.1,hu⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp hu
        exact mem_iUnion.mpr ⟨i,hi,fun hk' ↦ hx.2 (mem_iUnion.mpr ⟨i,hk'⟩)⟩
    have hRest : volume (U\⋃ i,K i)≤ENNReal.ofReal ε := by
      calc
        _≤volume (E∪⋃ i,S i\K i) := measure_mono hSub
        _≤volume E+volume (⋃ i,S i\K i) := measure_union_le _ _
        _≤∑ i : Fin (m*m),volume (S i\K i) := by
          rw [hNull,zero_add]
          exact measure_iUnion_fintype_le volume _
        _≤∑ _i : Fin (m*m),ENNReal.ofReal ξ := Finset.sum_le_sum fun i _ ↦ (hVol i).le
        _=ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hξ.le)]
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          congr 1
          dsimp [ξ]
          field_simp [show (0:ℝ)<((m*m:ℕ):ℝ) by exact_mod_cast Nat.mul_pos hm hm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRest).trans_eq (ENNReal.toReal_ofReal hε.le)

end NHBandPoisson
