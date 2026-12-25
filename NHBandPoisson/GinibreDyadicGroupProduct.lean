module

public import NHBandPoisson.GinibreFinDyadicIntervals
public import NHBandPoisson.GinibreOrderedIntervalList
public import NHBandPoisson.GinibreBridgeConvolution

/-! A subadditive length of an ordered product is controlled by the
largest block at each dyadic scale. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace NHBandPoisson

variable {G : Type*} [Group G] {L : ℕ}

def ginibreGroupIntervalProduct (x : Fin L → G) (a b : ℕ) : G :=
  if hb : b≤L then ginibreOrderedFinProduct (ginibreIntervalSlice x a b hb) else 1

theorem ginibreGroupIntervalProduct_add_adjacent (x : Fin L → G)
    {a b c : ℕ} (hab : a≤b) (hbc : b≤c) (hc : c≤L) :
    ginibreGroupIntervalProduct x a b*ginibreGroupIntervalProduct x b c=
      ginibreGroupIntervalProduct x a c := by
  unfold ginibreGroupIntervalProduct
  rw [dite_eq_left (hbc.trans hc),dite_eq_left hc,dite_eq_left hc]
  exact prod_ginibreIntervalSlice_mul x hab hbc hc

set_option maxHeartbeats 3700000 in
theorem ginibreGroupIntervalProduct_length_le_finset {ι : Type*} [DecidableEq ι]
    (ℓ : G → ℝ) (h₀ : ∀ g, 0≤ℓ g) (hOne : ℓ 1=0) (hMul : ∀ a b, ℓ (a*b)≤ℓ a+ℓ b)
    (x : Fin L → G) (lo hi : ι → ℕ) (C : Finset ι) {a b : ℕ} (hab : a≤b) (hb : b≤L)
    (hBounds : ∀ i∈C, a≤lo i ∧ lo i<hi i ∧ hi i≤b)
    (hDisj : (C : Set ι).PairwiseDisjoint (fun i ↦ Finset.Ico (lo i) (hi i)))
    (hCover : C.biUnion (fun i ↦ Finset.Ico (lo i) (hi i))=Finset.Ico a b) :
    ℓ (ginibreGroupIntervalProduct x a b)≤∑ i∈C, ℓ (ginibreGroupIntervalProduct x (lo i) (hi i)) := by
  revert hab hBounds hDisj hCover
  revert a
  intro a
  refine (Finset.strongInductionOn (p:=fun C ↦ ∀ a : ℕ, a≤b →
    (∀ i∈C, a≤lo i ∧ lo i<hi i ∧ hi i≤b) →
    (C : Set ι).PairwiseDisjoint (fun i ↦ Finset.Ico (lo i) (hi i)) →
    C.biUnion (fun i ↦ Finset.Ico (lo i) (hi i))=Finset.Ico a b →
    ℓ (ginibreGroupIntervalProduct x a b)≤∑ i∈C, ℓ (ginibreGroupIntervalProduct x (lo i) (hi i))) C ?_) a
  intro C ih a hab hBounds hDisj hCover
  by_cases he : a=b
  · subst a
    have hG : ginibreGroupIntervalProduct x b b=1 := by
      unfold ginibreGroupIntervalProduct
      rw [dite_eq_left hb]
      simp only [ginibreOrderedFinProduct,Nat.sub_self,List.ofFn_zero,List.prod_nil]
    rw [hG,hOne]
    exact Finset.sum_nonneg (fun _ _ ↦ h₀ _)
  · have ha : a<b := lt_of_le_of_ne hab he
    have hA : a∈C.biUnion (fun i ↦ Finset.Ico (lo i) (hi i)) := by
      rw [hCover]
      exact Finset.mem_Ico.mpr ⟨le_rfl,ha⟩
    obtain ⟨p,hp,hAp⟩ := Finset.mem_biUnion.mp hA
    have hP := hBounds p hp
    have hp₀ : lo p=a := le_antisymm (Finset.mem_Ico.mp hAp).1 hP.1
    let C' := C.erase p
    have hB' (q : ι) (hq : q∈C') : hi p≤lo q ∧ lo q<hi q ∧ hi q≤b := by
      have hq' := Finset.mem_erase.mp hq
      have hQ := hBounds q hq'.2
      refine ⟨?_,hQ.2⟩
      by_contra! h
      have hp' : lo q∈Finset.Ico (lo p) (hi p) := Finset.mem_Ico.mpr ⟨by rw [hp₀]; exact hQ.1,h⟩
      have hq'': lo q∈Finset.Ico (lo q) (hi q) := Finset.mem_Ico.mpr ⟨le_rfl,hQ.2.1⟩
      exact Finset.disjoint_left.mp (hDisj hp hq'.2 hq'.1.symm) hp' hq''
    have hD' : (C' : Set ι).PairwiseDisjoint (fun i ↦ Finset.Ico (lo i) (hi i)) :=
      fun q hq r hr hqr ↦ hDisj (Finset.mem_of_mem_erase hq) (Finset.mem_of_mem_erase hr) hqr
    have hC' : C'.biUnion (fun i ↦ Finset.Ico (lo i) (hi i))=Finset.Ico (hi p) b := by
      ext j
      constructor
      · intro hj
        obtain ⟨q,hq,hJ⟩ := Finset.mem_biUnion.mp hj
        have h := hB' q hq
        exact Finset.mem_Ico.mpr ⟨h.1.trans (Finset.mem_Ico.mp hJ).1,
          (Finset.mem_Ico.mp hJ).2.trans_le h.2.2⟩
      · intro hj
        have hI : j∈Finset.Ico a b := Finset.mem_Ico.mpr
          ⟨(by rw [← hp₀]; exact hP.2.1.le.trans (Finset.mem_Ico.mp hj).1),(Finset.mem_Ico.mp hj).2⟩
        rw [← hCover] at hI
        obtain ⟨q,hq,hqj⟩ := Finset.mem_biUnion.mp hI
        have hqp : q≠p := by
          intro he
          subst q
          exact (not_lt_of_ge (Finset.mem_Ico.mp hj).1) (Finset.mem_Ico.mp hqj).2
        exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_erase.mpr ⟨hqp,hq⟩,hqj⟩
    have hSub : C' ⊂ C := Finset.erase_ssubset hp
    have hI := ih C' hSub (hi p) hP.2.2 hB' hD' hC'
    have hap : a≤hi p := by rw [← hp₀]; exact hP.2.1.le
    rw [← ginibreGroupIntervalProduct_add_adjacent x hap hP.2.2 hb,← hp₀]
    refine (hMul _ _).trans ((add_le_add le_rfl hI).trans_eq ?_)
    rw [add_comm]
    exact Finset.sum_erase_add _ _ hp

def ginibreDyadicGroupMaximum (ℓ : G → ℝ) (x : Fin L → G) (d b : ℕ) : ℝ :=
  (Finset.range (2^(d-b))).sup' ⟨0,Finset.mem_range.mpr (Nat.pow_pos (by decide))⟩
    (fun j ↦ ℓ (ginibreGroupIntervalProduct x (j*2^b) ((j+1)*2^b)))

theorem ginibreDyadicGroupMaximum_nonneg (ℓ : G → ℝ) (h₀ : ∀ g, 0≤ℓ g)
    (x : Fin L → G) (d b : ℕ) : 0≤ginibreDyadicGroupMaximum ℓ x d b := by
  unfold ginibreDyadicGroupMaximum
  let f (j : ℕ) := ℓ (ginibreGroupIntervalProduct x (j*2^b) ((j+1)*2^b))
  have h0 : 0∈Finset.range (2^(d-b)) := Finset.mem_range.mpr (Nat.pow_pos (by decide))
  exact (h₀ _).trans (Finset.le_sup' f h0)

set_option maxHeartbeats 3700000 in
theorem ginibreGroupIntervalProduct_length_le_dyadic_of_length_le (ℓ : G → ℝ)
    (h₀ : ∀ g, 0≤ℓ g) (hOne : ℓ 1=0) (hMul : ∀ a b, ℓ (a*b)≤ℓ a+ℓ b)
    (x : Fin L → G) {d a b r : ℕ} (hab : a≤b) (hb : b≤L) (hd : b≤2^d)
    (hr : r≤d) (hLength : b-a≤2^r) :
    ℓ (ginibreGroupIntervalProduct x a b)≤
      ∑ v∈Finset.range (r+1), 2*ginibreDyadicGroupMaximum ℓ x d v := by
  let C := ginibreDyadicCover d a b
  let lo (v : ℕ × ℕ) := v.2*2^v.1
  let hi (v : ℕ × ℕ) := (v.2+1)*2^v.1
  let f (v : ℕ × ℕ) := ℓ (ginibreGroupIntervalProduct x (lo v) (hi v))
  have hB (v : ℕ × ℕ) (hv : v∈C) : a≤lo v ∧ lo v<hi v ∧ hi v≤b := by
    have h := (Finset.mem_filter.mp (mem_ginibreDyadicCover.mp hv).2).2.1
    exact ⟨h.1,Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos (by decide)),h.2⟩
  have hCover : C.biUnion (fun v ↦ Finset.Ico (lo v) (hi v))=Finset.Ico a b :=
    biUnion_ginibreDyadicCover hd
  have hDisj : (C : Set (ℕ × ℕ)).PairwiseDisjoint (fun v ↦ Finset.Ico (lo v) (hi v)) :=
    pairwiseDisjoint_ginibreDyadicCover _ _ _
  have hh := ginibreGroupIntervalProduct_length_le_finset ℓ h₀ hOne hMul x lo hi C hab hb hB hDisj hCover
  refine hh.trans ?_
  change (∑ v∈C, f v)≤_
  unfold C
  rw [ginibreDyadicCover_eq_levelUnion,Finset.sum_biUnion (pairwiseDisjoint_ginibreDyadicCover_levels d a b)]
  simp only [Finset.sum_map]
  let g (v : ℕ) := ∑ j∈ginibreDyadicMaximalIndices d v a b, f (v,j)
  have hSum : (∑ v∈Finset.range (r+1),g v)=(∑ v∈Finset.range (d+1),g v) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))
    intro v _ hv
    have hEmpty : ginibreDyadicMaximalIndices d v a b=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hInside := (Finset.mem_filter.mp hi).2.1
      unfold ginibreDyadicContained at hInside
      rw [Nat.add_mul,one_mul] at hInside
      have hPow : 2^v≤b-a := by omega
      have h := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (hPow.trans hLength)
      exact hv (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp only [g,hEmpty,Finset.sum_empty]
  change (∑ v∈Finset.range (d+1),g v)≤_
  rw [← hSum]
  apply Finset.sum_le_sum
  intro v _
  let S := ginibreDyadicMaximalIndices d v a b
  let M := ginibreDyadicGroupMaximum ℓ x d v
  have hM : 0≤M := ginibreDyadicGroupMaximum_nonneg ℓ h₀ x d v
  calc
    _ ≤ ∑ _ ∈ S, M := Finset.sum_le_sum fun j hj ↦ by
      change f (v,j)≤M
      have hJ : j∈Finset.range (2^(d-v)) := (Finset.mem_filter.mp hj).1
      exact Finset.le_sup' (fun j : ℕ ↦ f (v,j)) hJ
    _ = (S.card:ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ginibreDyadicMaximalIndices_card_le d v a b) hM

theorem ginibreGroupIntervalProduct_length_le_dyadic (ℓ : G → ℝ)
    (h₀ : ∀ g,0≤ℓ g) (hOne : ℓ 1=0) (hMul : ∀ a b,ℓ (a*b)≤ℓ a+ℓ b)
    (x : Fin L → G) {d a b : ℕ} (hab : a≤b) (hb : b≤L) (hd : b≤2^d) :
    ℓ (ginibreGroupIntervalProduct x a b)≤
      ∑ v∈Finset.range (d+1),2*ginibreDyadicGroupMaximum ℓ x d v :=
  ginibreGroupIntervalProduct_length_le_dyadic_of_length_le ℓ h₀ hOne hMul x hab hb hd
    le_rfl ((Nat.sub_le b a).trans hd)

end NHBandPoisson
