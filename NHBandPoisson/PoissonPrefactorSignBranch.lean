module

public import NHBandPoisson.PoissonPrefactorSignTable
public import NHBandPoisson.PoissonPrefactorLocalStatement

/-! Passing from the fixed sign window to the actual branch derivative.
A fixed interior layer suffices for the whole window. The union over
at most W² rows costs at most W⁻¹ in the conditional probability. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

theorem probe_fixed_row_union (h : ProbeFixedRowTail)
    {δ D p : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hD : 0≤D) (hp : 0<p) (hp' : p≤2) :
    ∃ B : ℕ, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, n+1 ≤ W^2 →
      ∀ (r : Fin (n+1)) (b : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ),
      0≤q → q≤1-δ → ∀ y : Fin n → ℝ, (∀ e, |y e|≤D) →
      (∑ z∈growingDensityPinnedFeasibleTables W r,
        if ∃ i∈Finset.univ.filter (ProbeInteriorRow B r),
          kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z i)
        then growingDensityPinnedFixedSignTableProbability W r b κ q y z else 0) ≤
        (W:ℝ)⁻¹ := by
  classical
  obtain ⟨B,hB⟩ := h δ hδ hδ' D hD p hp hp'
  refine ⟨B,?_⟩
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hB,eventually_ge_atTop (2:ℕ),hCast.eventually_ge_atTop (12/δ)]
    with W h hW₂ hδW
  intro n hPath r transverse κ q hq hq' y hy
  let w := (W:ℝ)
  have hw : 0<w := by unfold w; positivity
  let T := Finset.univ.filter (ProbeInteriorRow B r)
  let S := growingDensityPinnedFeasibleTables W r
  let P := growingDensityPinnedFixedSignTableProbability W r transverse κ q y
  have hRow (i : Fin (n+1)) (hi : i ∈ T) :=
    h n hPath r transverse κ q hq hq' y hy i (Finset.mem_filter.mp hi).2
  let bad (z : KernelFullTable n) (i : Fin (n+1)) :=
    kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z i)
  have hδW' : 12≤δ*w := by
    have := (div_le_iff₀ hδ).mp hδW
    linarith
  have hP (z : KernelFullTable n) (hz : z∈S) : 0≤P z :=
    (growingDensityPinnedFixedSignTableProbability_bounds hW₂ r transverse κ q δ D hq hδ hq'
      hδW' hD y hy z hz).1
  have hPoint (z : KernelFullTable n) (hz : z∈S) :
      (if ∃ i∈T,bad z i then P z else 0)≤∑ i∈T,if bad z i then P z else 0 := by
    have hNon (i : Fin (n+1)) : 0≤(if bad z i then P z else 0) := by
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
    _ ≤ ∑ z∈S,∑ i∈T,if bad z i then P z else 0 := Finset.sum_le_sum hPoint
    _ = ∑ i∈T,∑ z∈S,if bad z i then P z else 0 := Finset.sum_comm
    _ ≤ ∑ _i∈T,w^((-1:ℝ)-2) := Finset.sum_le_sum fun i hi ↦ hRow i hi
    _ = (T.card:ℝ)*w^((-1:ℝ)-2) := by simp [nsmul_eq_mul]
    _ ≤ w^2*w^((-1:ℝ)-2) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_add hw,← Real.rpow_neg_one]; push_cast; congr 1; ring

/-- The score is small for the full branch as soon as the local
increments are small on a fixed window of interior rows. -/
theorem exists_probeBranch_sign_score {Q D : ℝ}
    (hTail : ProbeFixedRowTail) (hQ₀ : 0<Q) (hQ₁ : Q<1) (hD : 0≤D) :
    ∃ k B : ℕ, ∃ ε>0, ∀ᶠ W : ℕ in atTop,
      ∀ q∈Icc 0 Q, ∀ m : ℕ, m+2 ≤ W^2 →
      ∀ (branch : Bool) (r : Fin (m+2)) (i j : Fin m), i.succ=j.castSucc →
      (∀ b : Fin m, b=i ∨ b=j → k≤b.val ∧ b.val+k<m) →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) →
      (∀ b : Fin m, b=i ∨ b=j → ∀ u : Fin m, u.val≤b.val+k → b.val≤u.val+k →
        ProbeInteriorRow B r u.succ.castSucc ∧ ProbeInteriorRow B r u.succ.succ ∧
        |y u.castSucc|≤ε ∧ |y u.succ|≤ε) →
      |growingDensityPinnedBranchLogScore W r branch q y i.succ|≤1/64 := by
  classical
  obtain ⟨L,hL,hTrans⟩ := exists_growingDensityPinnedFrozenTransfer_relative hQ₀.le hQ₁
  obtain ⟨k,ε,hε,hSmall,hTable⟩ := exists_probeBranch_tableScore_fixed
    hQ₀.le hQ₁ hD hL (by norm_num : (0:ℝ)<1/128)
  let δ := 1-Q
  have hδ : 0<δ := sub_pos.mpr hQ₁
  let p := ε/2
  have hp : 0<p := half_pos hε
  have hp' : p≤2 := by unfold p; linarith
  obtain ⟨B,hB⟩ := probe_fixed_row_union hTail hδ (by unfold δ; linarith) hD hp hp'
  refine ⟨k,B,ε,hε,?_⟩
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hB,eventually_ge_atTop (2:ℕ),hCast.eventually_ge_atTop (12/δ),
    hCast.eventually_ge_atTop (1/p),hCast.eventually_ge_atTop 1792]
      with W hBad hW hWide hpW hwLarge
  intro q hq m hPath branch r i j hij hPadded y hy hY
  let w : ℝ := W
  let T := Finset.univ.filter (ProbeInteriorRow B r)
  let S := growingDensityPinnedFeasibleTables W r
  let bad (z : KernelFullTable (m+1)) := ∃ b∈T,kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z b)
  let G := S.filter (fun z ↦ ¬bad z)
  have hG : G⊆S := Finset.filter_subset _ _
  have hwpos : 0<W := by omega
  have hw : 0<w := Nat.cast_pos.mpr hwpos
  have hδW : 12≤δ*(W:ℝ) := by simpa only [mul_comm δ (W:ℝ)] using (div_le_iff₀ hδ).mp hWide
  have hq' : q≤1-δ := by unfold δ; linarith [hq.2]
  have hwp : 1≤w*p := (div_le_iff₀ hp).mp hpW
  have hpε : p≤ε := half_le_self hε.le
  have hOff (b : Fin m) (hb : b=i ∨ b=j) : b.succ.castSucc ≠ r :=
    (hY b hb b (by omega) (by omega)).1.2.2
  have hLocal (z : KernelFullTable (m+1)) (hz : z∈G) :
      |growingDensityPinnedFixedTableScoreNumerator W r branch q y z i.succ|≤
        1/128*growingDensityPinnedFixedTableBranchMass W r branch q y z := by
    obtain ⟨hzS,hzG⟩ := Finset.mem_filter.mp hz
    have hGood (b : Fin (m+2)) (hb : b∈T) : ¬kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z b) :=
      fun h ↦ hzG ⟨b,hb,h⟩
    have hCap (b : Fin (m+2)) (hb : b∈T) : |(growingDensityPinnedTableCapacity W r z.1 b:ℝ)/w-(1-q)|≤ε :=
      (growingDensityPinnedGoodRow_capacity_close hwpos r b z hzS (hGood b hb) hwp).trans (by unfold p; linarith)
    refine hTable W q hq m branch r i j hij hOff hPadded y hy z ?_ ?_
    · intro b hb
      obtain ⟨hI,_,hx,hy'⟩ := hY b hb b (by omega) (by omega)
      exact ⟨hCap _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩),hx,hy'⟩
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
      have hPlus := (growingDensityPinnedGoodRow_mark_close hwpos z _ o hAdj (hGood _ hI)).trans hpε
      have hMinus := (growingDensityPinnedGoodRow_mark_close hwpos z _ o hAdj' (hGood _ hI')).trans hpε
      have h := hTrans q hq ε hε.le hSmall _ _ _ _ _
        (hCap _ hI) hPlus hMinus (hx) (hy') l r₀
      change |growingDensityPinnedTransverseInteriorTransfer W r q y z u l r₀-kernelReferenceTransfer q l r₀|≤_ at h
      exact h
  have hTail (κ : OpenPathEdgeAssignment (m+1)) :
      (∑ z∈S\G,growingDensityPinnedFixedSignTableProbability W r branch κ q y z)≤w⁻¹ := by
    have hFilter : S\G=S.filter bad := by
      ext z
      by_cases hz : z∈S <;> by_cases hb : bad z <;> simp [G,hz,hb]
    rw [hFilter,Finset.sum_filter]
    exact hBad (m+1) hPath r branch κ q hq.1 hq' y hy
  have h := abs_growingDensityPinnedBranchLogScore_le_of_typical hW r branch q δ D hq.1 hδ hq'
    hδW hD y hy i.succ G hG (1/128) w⁻¹ (by norm_num) hTail hLocal
  have hi : w⁻¹≤1/1792 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hwLarge
  exact h.trans (by linarith only [hi])

end NHBandPoisson
