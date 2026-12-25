module

public import NHBandPoisson.PoissonBranchMean

/-! A single row tail suffices simultaneously for both deletion branches.
The tested interval may be disjoint from the pin and from both endpoints. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


def ProbeInteriorRow (W : ℕ) (r i : Fin (n+1)) : Prop :=
  (2*growingDensityPinnedBufferLength W ≤ i.val ∧
    (i.val+2*growingDensityPinnedBufferLength W ≤ r.val ∨
      r.val+2*growingDensityPinnedBufferLength W ≤ i.val)) ∧
  i.val+2*growingDensityPinnedBufferLength W ≤ n ∧ i ≠ r

noncomputable instance (W : ℕ) (r : Fin (n+1)) : DecidablePred (ProbeInteriorRow W r) :=
  fun _ ↦ Classical.propDecidable _

def ProbeInteriorRowTail : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ D : ℝ, 0≤D → ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, n+1 ≤ W^2 →
    ∀ (r : Fin (n+1)) (b : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ),
    0≤q → q≤1-δ → ∀ y : Fin n → ℝ, (∀ e, |y e|≤D) →
    ∀ i, ProbeInteriorRow W r i →
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if kernelReferenceRowBad W q ((W:ℝ)^(-(1:ℝ)/20)) (kernelReferenceRowsOfTable z i)
      then growingDensityPinnedFixedSignTableProbability W r b κ q y z else 0) ≤
        (W:ℝ)^((-1:ℝ)-2)

private theorem probe_interior_union (h : ProbeInteriorRowTail) (δ : ℝ) (hδ : 0<δ)
    (hδ' : δ<1) (D : ℝ) (hD : 0≤D) :
    ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, n+1 ≤ W^2 →
      ∀ (r : Fin (n+1)) (b : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ),
      0≤q → q≤1-δ → ∀ y : Fin n → ℝ, (∀ e, |y e|≤D) →
      (∑ z∈growingDensityPinnedFeasibleTables W r,
        if ∃ i∈Finset.univ.filter (ProbeInteriorRow W r),
          kernelReferenceRowBad W q ((W:ℝ)^(-(1:ℝ)/20)) (kernelReferenceRowsOfTable z i)
        then growingDensityPinnedFixedSignTableProbability W r b κ q y z else 0) ≤
        (W:ℝ)^(-1:ℝ) := by
  classical
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h δ hδ hδ' D hD,eventually_ge_atTop (2:ℕ),hCast.eventually_ge_atTop (12/δ)]
    with W h hW₂ hδW
  intro n hPath r transverse κ q hq hq' y hy
  let w := (W:ℝ)
  have hw : 0<w := by unfold w; positivity
  let T := Finset.univ.filter (ProbeInteriorRow W r)
  let S := growingDensityPinnedFeasibleTables W r
  let p := growingDensityPinnedFixedSignTableProbability W r transverse κ q y
  have hRow (i : Fin (n+1)) (hi : i ∈ T) :=
    h n hPath r transverse κ q hq hq' y hy i (Finset.mem_filter.mp hi).2
  let bad (z : KernelFullTable n) (i : Fin (n+1)) :=
    kernelReferenceRowBad W q (w^(-(1:ℝ)/20)) (kernelReferenceRowsOfTable z i)
  have hδW' : 12≤δ*w := by
    have := (div_le_iff₀ hδ).mp hδW
    linarith
  have hP (z : KernelFullTable n) (hz : z∈S) : 0≤p z :=
    (growingDensityPinnedFixedSignTableProbability_bounds hW₂ r transverse κ q δ D hq hδ hq'
      hδW' hD y hy z hz).1
  have hPoint (z : KernelFullTable n) (hz : z∈S) :
      (if ∃ i∈T,bad z i then p z else 0)≤∑ i∈T,if bad z i then p z else 0 := by
    have hNon (i : Fin (n+1)) : 0≤(if bad z i then p z else 0) := by
      split <;> simp [hP z hz]
    by_cases h : ∃ i∈T,bad z i
    · rw [ite_eq_left h]
      obtain ⟨i,hi,hBad⟩ := h
      simpa only [ite_eq_left hBad] using Finset.single_le_sum (fun j _ ↦ hNon j) hi
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun j _ ↦ hNon j
  have hCard : (T.card:ℝ)≤w^2 := by
    have ht : T.card≤n+1 := (Finset.card_le_card (Finset.subset_univ T)).trans_eq (by simp)
    unfold w
    exact_mod_cast ht.trans hPath
  calc
    _ ≤ ∑ z∈S,∑ i∈T,if bad z i then p z else 0 := Finset.sum_le_sum hPoint
    _ = ∑ i∈T,∑ z∈S,if bad z i then p z else 0 := Finset.sum_comm
    _ ≤ ∑ _i∈T,w^((-1:ℝ)-2) := Finset.sum_le_sum fun i hi ↦ hRow i hi
    _ = (T.card:ℝ)*w^((-1:ℝ)-2) := by simp [nsmul_eq_mul]
    _ ≤ w^2*w^((-1:ℝ)-2) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_add hw]; push_cast; congr 1; ring

theorem exists_probeBranch_score_of_tail {Q : ℝ}
    (hTailRow : ProbeInteriorRowTail) (hQ₀ : 0<Q) (hQ₁ : Q<1) (D N : ℝ)
    (hD : 0≤D) (hN : 0≤N) :
    ∃ a>0, ∃ C≥0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ m : ℕ, m+2 ≤ W^2 →
      ∀ (branch : Bool) (r : Fin (m+2)) (i j : Fin m), i.succ=j.castSucc →
      (∀ b : Fin m, b=i ∨ b=j → k≤b.val ∧ b.val+k<m) →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) →
      (∀ b : Fin m, b=i ∨ b=j → ∀ u : Fin m, u.val≤b.val+k → b.val≤u.val+k →
        ProbeInteriorRow W r u.succ.castSucc ∧ ProbeInteriorRow W r u.succ.succ ∧
        |y u.castSucc|≤N*(W:ℝ)^(-(1:ℝ)/20) ∧ |y u.succ|≤N*(W:ℝ)^(-(1:ℝ)/20)) →
      |growingDensityPinnedBranchLogScore W r branch q y i.succ|≤C*(W:ℝ)^(-(1:ℝ)/40) := by
  classical
  obtain ⟨L,hL,hTrans⟩ := exists_growingDensityPinnedFrozenTransfer_relative hQ₀.le hQ₁
  let A := 2+N
  have hA : 0<A := by unfold A; positivity
  obtain ⟨a,ha,K,hK,hTable⟩ := exists_probeBranch_tableScore
    hQ₀.le hQ₁ D (L*A) A hD (mul_nonneg hL hA.le) hA.le
  let δ := 1-Q
  have hδ : 0<δ := sub_pos.mpr hQ₁
  refine ⟨a,ha,K+14,by positivity,?_⟩
  have hBad := probe_interior_union hTailRow δ hδ (by unfold δ; linarith) D hD
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/20 by norm_num)).comp hCast).eventually_le_const
    (show 0<δ/(2*A) by positivity)
  filter_upwards [hTable,hBad,eventually_ge_atTop (2:ℕ),hSmall,
    hCast.eventually_ge_atTop (12/δ)]
    with W hTable hBad hW hSmall hWide
  intro k q hq m hPath branch r i j hij hPadded y hy hY
  let w : ℝ := W
  let p := w^(-(1:ℝ)/20)
  let t := w^(-(1:ℝ)/40)
  let T := Finset.univ.filter (ProbeInteriorRow W r)
  let S := growingDensityPinnedFeasibleTables W r
  let bad (z : KernelFullTable (m+1)) := ∃ b∈T,kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z b)
  let G := S.filter (fun z ↦ ¬bad z)
  have hG : G⊆S := Finset.filter_subset _ _
  have hwpos : 0<W := by omega
  have hw : 0<w := Nat.cast_pos.mpr hwpos
  have hw₁ : 1≤w := by unfold w; exact_mod_cast (show 1≤W by omega)
  have hδW : 12≤δ*(W:ℝ) := by simpa only [mul_comm δ (W:ℝ)] using (div_le_iff₀ hδ).mp hWide
  have hq' : q≤1-δ := by unfold δ; linarith [hq.2]
  have hp : 0≤p := by unfold p; positivity
  have ht : 0≤t := by unfold t; positivity
  have hSmall' : A*p≤δ/2 := by
    have hs : p≤δ/(2*A) := by simpa only [Function.comp_apply,p,w,neg_div] using hSmall
    have hh := (le_div_iff₀ (show 0<2*A by positivity)).mp hs
    linarith only [hh]
  have hpW : 1≤w*p := by
    have h : 1/w≤p := by
      rw [one_div,← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)
    simpa only [mul_comm w p] using (div_le_iff₀ hw).mp h
  have hAp : p≤A*p := le_mul_of_one_le_left hp (by unfold A; linarith)
  have hAp₂ : 2*p≤A*p := mul_le_mul_of_nonneg_right (by unfold A; linarith) hp
  have hNp : N*p≤A*p := mul_le_mul_of_nonneg_right (by unfold A; linarith) hp
  have hOff (b : Fin m) (hb : b=i ∨ b=j) : b.succ.castSucc ≠ r :=
    (hY b hb b (by omega) (by omega)).1.2.2
  have hLocal (z : KernelFullTable (m+1)) (hz : z∈G) :
      |growingDensityPinnedFixedTableScoreNumerator W r branch q y z i.succ|≤
        K*t*growingDensityPinnedFixedTableBranchMass W r branch q y z := by
    obtain ⟨hzS,hzG⟩ := Finset.mem_filter.mp hz
    have hGood (b : Fin (m+2)) (hb : b∈T) : ¬kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z b) :=
      fun h ↦ hzG ⟨b,hb,h⟩
    have hCap (b : Fin (m+2)) (hb : b∈T) : |(growingDensityPinnedTableCapacity W r z.1 b:ℝ)/w-(1-q)|≤A*p :=
      (growingDensityPinnedGoodRow_capacity_close hwpos r b z hzS (hGood b hb) hpW).trans hAp₂
    refine hTable q hq m branch r i j hij hOff hPadded y hy z ?_ ?_
    · intro b hb
      obtain ⟨hI,_,hx,hy'⟩ := hY b hb b (by omega) (by omega)
      exact ⟨hCap _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩),hx.trans hNp,hy'.trans hNp⟩
    · intro b hb u hu₁ hu₂ l r₀
      obtain ⟨hu,hv,hx,hy'⟩ := hY b hb u hu₁ hu₂
      have hI : u.succ.castSucc ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
      have hI' : u.succ.succ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
      rw [probeBranchInteriorTransfer_off branch W r q y z u hu.2.2]
      let o := growingDensityPinnedColumnOwner r u.succ
      have hInc := growingDensityPinnedColumnOwner_incident r u.succ
      have hAdj : OpenAdjacent u.succ.castSucc o := by
        rcases hInc with he|he
        · exact Or.inl he.symm
        · rw [show o=u.succ.succ from he]
          exact Or.inr (Or.inl rfl)
      have hAdj' : OpenAdjacent u.succ.succ o := by
        rcases hInc with he|he
        · rw [show o=u.succ.castSucc from he]
          exact Or.inr (Or.inr rfl)
        · exact Or.inl he.symm
      have hPlus := (growingDensityPinnedGoodRow_mark_close hwpos z _ o hAdj (hGood _ hI)).trans hAp
      have hMinus := (growingDensityPinnedGoodRow_mark_close hwpos z _ o hAdj' (hGood _ hI')).trans hAp
      have h := hTrans q hq (A*p) (by positivity) hSmall' _ _ _ _ _
        (hCap _ hI) hPlus hMinus (hx.trans hNp) (hy'.trans hNp) l r₀
      change |growingDensityPinnedTransverseInteriorTransfer W r q y z u l r₀-kernelReferenceTransfer q l r₀|≤_ at h
      rwa [← mul_assoc] at h
  have hTail (κ : OpenPathEdgeAssignment (m+1)) :
      (∑ z∈S\G,growingDensityPinnedFixedSignTableProbability W r branch κ q y z)≤w⁻¹ := by
    have hFilter : S\G=S.filter bad := by
      ext z
      by_cases hz : z∈S <;> by_cases hb : bad z <;> simp [G,hz,hb]
    rw [hFilter,Finset.sum_filter]
    have h := hBad (m+1) hPath r branch κ q hq.1 hq' y hy
    rw [Real.rpow_neg_one] at h
    exact h
  have h := abs_growingDensityPinnedBranchLogScore_le_of_typical hW r branch q δ D hq.1 hδ hq'
    hδW hD y hy i.succ G hG (K*t) w⁻¹ (mul_nonneg hK ht) hTail hLocal
  have hwT : w⁻¹≤t := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)
  exact h.trans (by nlinarith only [hwT] : K*t+14*w⁻¹≤(K+14)*t)

end NHBandPoisson

