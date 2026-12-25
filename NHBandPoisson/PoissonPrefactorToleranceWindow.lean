module

public import NHBandPoisson.PoissonPrefactorSignFlat

/-! Section 4.1. For a prescribed error on typical tables, select a
fixed transfer window and a fixed row buffer. The remaining error
comes from exceptional tables, uniformly in the pin and the branch. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

/-- Each pair of neighboring rows gives the two marked entries and the
capacity needed to control its transfer matrix. The same constant works
for every path length. -/
private theorem exists_probeBranch_transfer_on_good_rows {Q : ℝ}
    (hQ₀ : 0 ≤ Q) (hQ₁ : Q < 1) :
    ∃ L ≥ 0, ∀ q ∈ Icc 0 Q, ∀ ε > 0, ε ≤ (1-Q)/2 → ∀ W : ℕ, 0 < W → 1 ≤ (W:ℝ)*(ε/2) →
      ∀ m : ℕ, ∀ (b : Bool) (r : Fin (m+2)) (y : Fin (m+1) → ℝ)
        (z : KernelFullTable (m+1)), z ∈ growingDensityPinnedFeasibleTables W r →
      ∀ u : Fin m, u.succ.castSucc ≠ r →
      (¬kernelReferenceRowBad W q (ε/2) (kernelReferenceRowsOfTable z u.succ.castSucc)) →
      (¬kernelReferenceRowBad W q (ε/2) (kernelReferenceRowsOfTable z u.succ.succ)) →
      |y u.castSucc| ≤ ε → |y u.succ| ≤ ε → ∀ i j,
      |probeBranchInteriorTransfer b W r q y z u i j - kernelReferenceTransfer q i j| ≤
        L*ε*kernelReferenceTransfer q i j := by
  obtain ⟨L,hL,hT⟩ := exists_growingDensityPinnedFrozenTransfer_relative hQ₀ hQ₁
  refine ⟨L,hL,?_⟩
  intro q hq ε hε hs W hW hw m b r y z hz u hu h₁ h₂ hx hy i j
  let o := growingDensityPinnedColumnOwner r u.succ
  have ho : o = u.succ.castSucc ∨ o = u.succ.succ := growingDensityPinnedColumnOwner_incident r u.succ
  have hAdj : OpenAdjacent u.succ.castSucc o ∧ OpenAdjacent u.succ.succ o := by
    rcases ho with h|h <;> rw [h]
    · exact ⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl),Or.inl rfl⟩
  have hA := growingDensityPinnedGoodRow_capacity_close hW r _ z hz h₁ hw
  rw [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] at hA
  have hp := (growingDensityPinnedGoodRow_mark_close hW z _ o hAdj.1 h₁).trans (half_le_self hε.le)
  have hm := (growingDensityPinnedGoodRow_mark_close hW z _ o hAdj.2 h₂).trans (half_le_self hε.le)
  rw [probeBranchInteriorTransfer_off b W r q y z u hu]
  exact hT q hq ε hε.le hs _ _ _ _ _ hA hp hm hx hy i j

/-- The typical tables contribute at most τ. The complementary tables
contribute at most fourteen times the union bound for their rows. -/
theorem exists_probeBranch_sign_score_tolerance {Q D τ : ℝ}
    (hQ₀ : 0<Q) (hQ₁ : Q<1) (hD : 0≤D) (hτ : 0<τ) :
    ∃ k B : ℕ, ∃ ε>0, ∀ᶠ W : ℕ in atTop,
      ∀ q∈Icc 0 Q, ∀ m : ℕ, m+2 ≤ W^2 →
      ∀ (branch : Bool) (r : Fin (m+2)) (i j : Fin m), i.succ=j.castSucc →
      (∀ b : Fin m, b=i ∨ b=j → k≤b.val ∧ b.val+k<m) →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) →
      (∀ b : Fin m, b=i ∨ b=j → ∀ u : Fin m, u.val≤b.val+k → b.val≤u.val+k →
        ProbeInteriorRow B r u.succ.castSucc ∧ ProbeInteriorRow B r u.succ.succ ∧
        |y u.castSucc|≤ε ∧ |y u.succ|≤ε) →
      |growingDensityPinnedBranchLogScore W r branch q y i.succ| ≤ τ + 14*(W:ℝ)⁻¹ := by
  classical
  obtain ⟨L,hL,hTrans⟩ := exists_probeBranch_transfer_on_good_rows hQ₀.le hQ₁
  obtain ⟨k,ε,hε,hSmall,hTable⟩ := exists_probeBranch_tableScore_fixed hQ₀.le hQ₁ hD hL hτ
  have hδ : 0<1-Q := sub_pos.mpr hQ₁
  let p := ε/2
  have hp : 0<p := half_pos hε
  have hp' : p≤2 := by unfold p; linarith
  obtain ⟨B,hB⟩ := probe_fixed_row_union poisson_fixed_row_tail hδ (by linarith) hD hp hp'
  refine ⟨k,B,ε,hε,?_⟩
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hB,eventually_ge_atTop (2:ℕ),hCast.eventually_ge_atTop (12/(1-Q)),
    hCast.eventually_ge_atTop (1/p)] with W hBad hW hWide hpW
  intro q hq m hPath branch r i j hij hPadded y hy hY
  let T := Finset.univ.filter (ProbeInteriorRow B r)
  let S := growingDensityPinnedFeasibleTables W r
  let bad (z : KernelFullTable (m+1)) := ∃ u∈T, kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z u)
  let G := S.filter (fun z ↦ ¬bad z)
  have hw : 0<W := by omega
  have hδW : 12≤(1-Q)*(W:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hWide
  have hq' : q≤1-(1-Q) := by simpa using hq.2
  have hwp : 1≤(W:ℝ)*p := (div_le_iff₀ hp).mp hpW
  refine abs_growingDensityPinnedBranchLogScore_le_of_typical hW r branch q (1-Q) D hq.1 hδ hq'
    hδW hD y hy i.succ G (Finset.filter_subset _ _) τ (W:ℝ)⁻¹ hτ.le ?_ ?_
  · intro κ
    have hFilter : S\G=S.filter bad := by
      ext z
      by_cases hz : z∈S <;> by_cases hb : bad z <;> simp [G,hz,hb]
    rw [hFilter,Finset.sum_filter]
    exact hBad (m+1) hPath r branch κ q hq.1 hq' y hy
  · intro z hz
    obtain ⟨hzS,hzG⟩ := Finset.mem_filter.mp hz
    have hg (u : Fin (m+2)) (hu : ProbeInteriorRow B r u) :
        ¬kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z u) :=
      fun h ↦ hzG ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,h⟩
    have hOff (b : Fin m) (hb : b=i ∨ b=j) : b.succ.castSucc ≠ r :=
      (hY b hb b (by omega) (by omega)).1.2.2
    refine hTable W q hq m branch r i j hij hOff hPadded y hy z ?_ ?_
    · intro b hb
      obtain ⟨hu,_,hx,hy'⟩ := hY b hb b (by omega) (by omega)
      refine ⟨?_,hx,hy'⟩
      exact (growingDensityPinnedGoodRow_capacity_close hw r _ z hzS (hg _ hu) hwp).trans
        (by unfold p; linarith)
    · intro b hb u hu₁ hu₂
      obtain ⟨hu,hv,hx,hy'⟩ := hY b hb u hu₁ hu₂
      exact hTrans q hq ε hε hSmall W hw hwp m branch r y z hzS u hu.2.2 (hg _ hu) (hg _ hv) hx hy'

end NHBandPoisson
