module

public import NHBandPoisson.CrossoverOpenFrameTransfer
public import NHBandPoisson.GinibreGreedyLocalTransfer

/-! A transfer product cut at the failed sites is bounded by their
individual costs and a family of disjoint retained interval products. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {L k : ℕ}
local notation "J" => Fin L
local notation "C" => Fin (L+1)
local notation "U" => (Matrix (Fin (k+1)) (Fin (k+1)) ℂ)ˣ
local notation "T" => GinibreLineInterval L

private theorem ginibreTransferBetweenCuts_congr_on (g h : J → U) (a b : C)
    (he : ∀ i ∈ ginibreCutInterval L a.val b.val, g i = h i) :
    ginibreTransferBetweenCuts g a b = ginibreTransferBetweenCuts h a b := by
  unfold ginibreTransferBetweenCuts
  congr 1
  apply congrArg List.ofFn
  funext i
  apply he
  apply mem_ginibreCutInterval.mpr
  apply Finset.mem_Ico.mpr
  have hi := i.isLt
  change a.val ≤ a.val+i.val ∧ a.val+i.val < b.val
  omega

private theorem ginibreLogTransferSize_mul_le (a b : U) :
    Real.log (ginibreMatrixTransferSize (a*b).val) ≤
      Real.log (k+1:ℝ) + Real.log (ginibreMatrixTransferSize a.val) +
        Real.log (ginibreMatrixTransferSize b.val) := by
  refine (Real.log_le_log (ginibreMatrixTransferSize_pos _)
    (ginibreMatrixTransferSize_mul_units_le a b)).trans_eq ?_
  rw [Real.log_mul (mul_ne_zero (by positivity) (ginibreMatrixTransferSize_pos _).ne')
      (ginibreMatrixTransferSize_pos _).ne',
    Real.log_mul (by positivity) (ginibreMatrixTransferSize_pos _).ne']

private theorem ginibreTransferLog_self (g : J → U) (a : C) :
    Real.log (ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a a).val) = 0 := by
  rw [ginibreTransferBetweenCuts_self]
  simp [ginibreMatrixTransferSize]

set_option maxHeartbeats 4300000 in
theorem crossoverDefectIntervalTransfer_exists_disjoint (g h : J → U) (D : Finset J)
    (cost : J → ℝ) (hSame : ∀ i ∉ D, g i = h i)
    (hSite : ∀ i ∈ D, Real.log (ginibreMatrixTransferSize (g i).val) ≤ cost i)
    {a b : C} (hab : a ≤ b) :
    let B := D ∩ ginibreCutInterval L a.val b.val
    ∃ F : Finset T, F.card ≤ B.card+1 ∧
      (↑F : Set T).PairwiseDisjoint ginibreLineIntervalSites ∧
      (∀ s ∈ F, a ≤ s.val.1 ∧ s.val.2 ≤ b) ∧
      Real.log (ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val) ≤
        2*(B.card:ℝ)*Real.log (k+1:ℝ) + (∑ i ∈ B, cost i) +
          ∑ s ∈ F, ginibreFrameIntervalTransferLog h s := by
  classical
  let B (a b : C) := D ∩ ginibreCutInterval L a.val b.val
  let H (g : J → U) (a b : C) :=
    Real.log (ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val)
  have hMem (a b : C) (i : J) : i ∈ B a b ↔ i ∈ D ∧ a.val ≤ i.val ∧ i.val < b.val := by
    rw [Finset.mem_inter,mem_ginibreCutInterval,Finset.mem_Ico]
  have hNone (a b : C) (hB : B a b = ∅) : H g a b = H h a b := by
    unfold H
    rw [ginibreTransferBetweenCuts_congr_on g h a b]
    intro i hi
    apply hSame
    intro hD
    have hMem : i ∈ B a b := Finset.mem_inter.mpr ⟨hD,hi⟩
    exact Finset.notMem_empty i (hB ▸ hMem)
  have hAux (m : ℕ) : ∀ {a b : C}, a ≤ b → (B a b).card = m →
    ∃ F : Finset T, F.card ≤ m+1 ∧
      (↑F : Set T).PairwiseDisjoint ginibreLineIntervalSites ∧
      (∀ s ∈ F, a ≤ s.val.1 ∧ s.val.2 ≤ b) ∧
      H g a b ≤ 2*(m:ℝ)*Real.log (k+1:ℝ)+(∑ i ∈ B a b,cost i)+
        ∑ s ∈ F, ginibreFrameIntervalTransferLog h s := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a b hab hCard
      by_cases hEmpty : B a b = ∅
      · have hm : m = 0 := by rw [← hCard,hEmpty,Finset.card_empty]
        subst m
        rcases lt_or_eq_of_le hab with hab | rfl
        · let s : T := ⟨(a,b),hab⟩
          refine ⟨{s},by simp,by simp,?_,?_⟩
          · intro t ht
            obtain rfl := Finset.mem_singleton.mp ht
            exact ⟨le_rfl,le_rfl⟩
          · rw [hNone a b hEmpty,hEmpty]
            simp only [Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul,Finset.sum_empty,
              add_zero,zero_add,Finset.sum_singleton]
            rfl
        · exact ⟨∅,by simp,by simp,by simp,by simp [hEmpty,H,ginibreTransferLog_self]⟩
      have hNE : (B a b).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      let i := (B a b).min' hNE
      let u : C := i.castSucc
      let v : C := i.succ
      have hi : i ∈ B a b := Finset.min'_mem _ _
      obtain ⟨hiD,ha,hb⟩ := (hMem a b i).mp hi
      have hau : a ≤ u := ha
      have huv : u ≤ v := by change i.val ≤ i.val+1; omega
      have hvb : v ≤ b := by change i.val+1 ≤ b.val; omega
      have hFirst : B a u = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hjD,hja,hju⟩ := (hMem a u j).mp hj
        have hj' : j ∈ B a b := (hMem a b j).mpr ⟨hjD,hja,(hju.trans hb)⟩
        exact (not_lt_of_ge (Finset.min'_le _ _ hj')) hju
      have hRest : B a b = insert i (B v b) := by
        ext j
        rw [Finset.mem_insert,hMem a b,hMem v b]
        constructor
        · intro hj
          rcases eq_or_ne j i with rfl | he
          · exact Or.inl rfl
          · have hle : i ≤ j := Finset.min'_le _ _ ((hMem a b j).mpr hj)
            have hlt : i < j := lt_of_le_of_ne hle (Ne.symm he)
            exact Or.inr ⟨hj.1,by
              change i.val+1 ≤ j.val
              exact Nat.succ_le_of_lt hlt,hj.2.2⟩
        · rintro (rfl|hj)
          · exact ⟨hiD,ha,hb⟩
          · exact ⟨hj.1,ha.trans ((Nat.le_succ i.val).trans (show i.val+1 ≤ j.val from hj.2.1)),hj.2.2⟩
      have hiOut : i ∉ B v b := fun hm => by
        have hi := ((hMem v b i).mp hm).2.1
        change i.val+1 ≤ i.val at hi
        omega
      have hSucc : m = (B v b).card+1 := by rw [← hCard,hRest,Finset.card_insert_of_notMem hiOut]
      obtain ⟨F,hFC,hFD,hF,hBound⟩ := ih _ (by omega) hvb rfl
      have hJoin : H g a b ≤ Real.log (k+1:ℝ)+H g a u+
          (Real.log (k+1:ℝ)+cost i+H g v b) := by
        unfold H
        rw [← ginibreTransferBetweenCuts_mul g hau (huv.trans hvb)]
        refine (ginibreLogTransferSize_mul_le _ _).trans (add_le_add le_rfl ?_)
        rw [← ginibreTransferBetweenCuts_mul g huv hvb,
          ginibreTransferBetweenCuts_oneSite g (a:=u) (b:=v) rfl]
        exact (ginibreLogTransferSize_mul_le _ _).trans
          (add_le_add (add_le_add le_rfl (hSite i hiD)) le_rfl)
      have hSum : ∑ j ∈ B a b,cost j = cost i+∑ j ∈ B v b,cost j := by
        rw [hRest,Finset.sum_insert hiOut]
      rcases lt_or_eq_of_le hau with hau | he
      · let s : T := ⟨(a,u),hau⟩
        have hs : s ∉ F := fun hm => by
          have hs := (hF s hm).1
          change i.val+1 ≤ a.val at hs
          omega
        refine ⟨insert s F,by rw [Finset.card_insert_of_notMem hs]; omega,?_,?_,?_⟩
        · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert]
          refine ⟨hFD,?_⟩
          intro t ht _
          exact ginibreLineIntervalSites_disjoint_of_end_le_left
            (show u ≤ t.val.1 from huv.trans (hF t ht).1)
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl|ht
          · exact ⟨le_rfl,huv.trans hvb⟩
          · exact ⟨(hau.le.trans huv).trans (hF t ht).1,(hF t ht).2⟩
        · rw [Finset.sum_insert hs,hSum,hSucc,Nat.cast_add,Nat.cast_one]
          rw [hNone a u hFirst] at hJoin
          exact hJoin.trans (by
            linarith only [hBound,show H h a u = ginibreFrameIntervalTransferLog h s from rfl])
      · refine ⟨F,by omega,hFD,?_,?_⟩
        · intro t ht
          exact ⟨(hau.trans huv).trans (hF t ht).1,(hF t ht).2⟩
        · have hz : H g a u = 0 := by rw [← he]; exact ginibreTransferLog_self g a
          rw [hSum,hSucc,Nat.cast_add,Nat.cast_one]
          exact hJoin.trans (by linarith only [hBound,hz])
  exact hAux _ hab rfl

end NHBandPoisson
