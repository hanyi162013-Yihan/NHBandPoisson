module

public import NHBandPoisson.GrowingDensityPinnedFrozenMessages
public import NHBandPoisson.GrowingDensityPinnedWindowConcentration

/-! Turn the checked normalized row and cut events into the numerical
input bounds needed by the frozen transfer and by the window witness. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

variable {W n m : ℕ}

theorem growingDensityPinnedGoodRow_mark_close (hW : 0<W) {q ε : ℝ}
    (x : KernelFullTable n) (i j : Fin (n+1)) (hAdj : OpenAdjacent i j)
    (hGood : ¬kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x i)) :
    |(x.2 i j:ℝ)/(W:ℝ)-(1-q)/3|≤ε := by
  have hW' : (0:ℝ)<W := by exact_mod_cast hW
  let k := ((pathNominalColumnEquiv i).symm ⟨j,hAdj⟩).val
  have h : |(x.2 i j:ℝ)-(W:ℝ)*(1-q)/3| ≤ (W:ℝ)*ε := by
    apply le_of_not_gt
    intro h'
    apply hGood
    refine Or.inr ⟨k,?_⟩
    change (W:ℝ)*ε < |(pathNominalRow x.2 i k:ℝ)-(W:ℝ)*(1-q)/3|
    unfold k
    rw [pathNominalRow_apply_of_supported hAdj]
    exact h'
  rw [show (x.2 i j:ℝ)/(W:ℝ)-(1-q)/3=((x.2 i j:ℝ)-(W:ℝ)*(1-q)/3)/(W:ℝ) by
    field_simp [hW'.ne']]
  rw [abs_div,abs_of_pos hW']
  exact (div_le_iff₀ hW').mpr (by linarith only [h])

theorem growingDensityPinnedGoodRow_capacity_close (hW : 0<W) (r i : Fin (n+1)) {q ε : ℝ}
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (hGood : ¬kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x i))
    (hεW : 1≤(W:ℝ)*ε) :
    |(growingDensityPinnedTableCapacity W r x.1 i:ℝ)/(W:ℝ)-(1-q)|≤2*ε := by
  let s : ℕ := if i=r then 1 else 0
  have hs : s≤1 := by unfold s; split <;> omega
  have hW' : (0:ℝ)<W := by exact_mod_cast hW
  have hL := (mem_kernelAllForcedProfiles hW x.1).mp (Finset.mem_sigma.mp hx).1 i
  have hCast : (growingDensityPinnedTableCapacity W r x.1 i:ℝ)=(W:ℝ)-(s:ℝ)-(x.1 i:ℝ) := by
    change ((W-s-x.1 i:ℕ):ℝ)=_
    rw [Nat.cast_sub (show x.1 i≤W-s by omega),Nat.cast_sub (show s≤W by omega)]
  have h : |(x.1 i:ℝ)-(W:ℝ)*q| ≤ (W:ℝ)*ε := le_of_not_gt fun h' ↦ hGood (Or.inl h')
  rw [hCast,show ((W:ℝ)-(s:ℝ)-(x.1 i:ℝ))/(W:ℝ)-(1-q)=
    (((W:ℝ)*q-(x.1 i:ℝ))-(s:ℝ))/(W:ℝ) by field_simp [hW'.ne']; ring]
  rw [abs_div,abs_of_pos hW']
  apply (div_le_iff₀ hW').mpr
  have hS : (s:ℝ)≤1 := by exact_mod_cast hs
  have hh := abs_sub ((W:ℝ)*q-(x.1 i:ℝ)) (s:ℝ)
  rw [abs_sub_comm ((W:ℝ)*q),show |(s:ℝ)|=(s:ℝ) from abs_of_nonneg (Nat.cast_nonneg s)] at hh
  nlinarith only [h,hS,hh,hεW]

theorem growingDensityPinnedGoodCut_near_rounded (W : ℕ) (q ε : ℝ) (hq : 0≤q) (hq' : q<1)
    (x : KernelFullTable n) (e : Fin n) (η : ℕ) (hη : (W:ℝ)*ε+1≤(η:ℝ))
    (hGood : ¬growingDensityTableRightCutBad W q ε x e) (hW : 0<W) :
    x.2 e.castSucc e.succ≤(W-kernelBalancedLevel W q)/3+η ∧
      (W-kernelBalancedLevel W q)/3≤x.2 e.castSucc e.succ+η := by
  let L := kernelBalancedLevel W q
  let a := W-L
  let b := a/3
  have hL : L≤W := (kernelBalancedLevel_le hW hq hq').trans (Nat.sub_le _ _)
  have hL₁ : (L:ℝ)≤(W:ℝ)*q := Nat.floor_le (by positivity)
  have hL₂ : (W:ℝ)*q<(L:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : (a:ℝ)=(W:ℝ)-(L:ℝ) := Nat.cast_sub hL
  have hb₁ : 3*b≤a := by dsimp only [b]; omega
  have hb₂ : a≤3*b+2 := by dsimp only [b]; omega
  have hb₁' : 3*(b:ℝ)≤a := by exact_mod_cast hb₁
  have hb₂' : (a:ℝ)≤3*(b:ℝ)+2 := by exact_mod_cast hb₂
  have hCenter : |(b:ℝ)-(W:ℝ)*(1-q)/3|≤1 := abs_le.mpr
    ⟨by linarith only [ha,hL₁,hL₂,hb₁',hb₂'],by linarith only [ha,hL₁,hL₂,hb₁',hb₂']⟩
  have hR : |(x.2 e.castSucc e.succ:ℝ)-(W:ℝ)*(1-q)/3|≤(W:ℝ)*ε := le_of_not_gt hGood
  have ht := abs_sub_le (x.2 e.castSucc e.succ:ℝ) ((W:ℝ)*(1-q)/3) (b:ℝ)
  rw [abs_sub_comm ((W:ℝ)*(1-q)/3)] at ht
  have h := abs_le.mp (show |(x.2 e.castSucc e.succ:ℝ)-(b:ℝ)|≤(η:ℝ) by
    linarith only [ht,hR,hCenter,hη])
  have hL' : (x.2 e.castSucc e.succ:ℝ)≤(b:ℝ)+(η:ℝ) := by linarith only [h.2]
  have hR' : (b:ℝ)≤(x.2 e.castSucc e.succ:ℝ)+(η:ℝ) := by linarith only [h.1]
  exact ⟨by exact_mod_cast hL',by exact_mod_cast hR'⟩

theorem exists_growingDensityPinnedTransverseInteriorTransfer_goodTable_relative {Q : ℝ}
    (hQ : 0≤Q) (hQ' : Q<1) :
    ∃ C≥0, ∀ q∈Icc 0 Q, ∀ (W : ℕ), 0<W → ∀ ε : ℝ, 0≤ε → 2*ε≤(1-Q)/2 →
      1≤(W:ℝ)*ε → ∀ (r : Fin (m+2)) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)),
        x∈growingDensityPinnedFeasibleTables W r → ∀ j : Fin m,
        ¬kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x j.succ.castSucc) →
        ¬kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x j.succ.succ) →
        |y j.castSucc|≤ε → |y j.succ|≤ε →
        ∀ s t, |growingDensityPinnedTransverseInteriorTransfer W r q y x j s t-kernelReferenceTransfer q s t|≤
          C*ε*kernelReferenceTransfer q s t := by
  obtain ⟨C,hC,h⟩ := exists_growingDensityPinnedFrozenTransfer_relative hQ hQ'
  refine ⟨2*C,by positivity,?_⟩
  intro q hq W hW ε hε hε' hεW r y x hx j hGood hGood' hL hR s t
  let b := growingDensityPinnedColumnOwner r j.succ
  have hInc := growingDensityPinnedColumnOwner_incident r j.succ
  have hAdj : OpenAdjacent j.succ.castSucc b := by
    rcases hInc with he|he
    · exact Or.inl he.symm
    · rw [show b=j.succ.succ from he]
      exact Or.inr (Or.inl rfl)
  have hAdj' : OpenAdjacent j.succ.succ b := by
    rcases hInc with he|he
    · rw [show b=j.succ.castSucc from he]
      exact Or.inr (Or.inr rfl)
    · exact Or.inl he.symm
  have hA := growingDensityPinnedGoodRow_capacity_close hW r j.succ.castSucc x hx hGood hεW
  have hp := growingDensityPinnedGoodRow_mark_close hW x j.succ.castSucc b hAdj hGood
  have hm := growingDensityPinnedGoodRow_mark_close hW x j.succ.succ b hAdj' hGood'
  have h2 : ε≤2*ε := by linarith
  have hh := h q hq (2*ε) (by positivity) hε' _ _ _ _ _ hA (hp.trans h2) (hm.trans h2)
    (hL.trans h2) (hR.trans h2) s t
  change |growingDensityPinnedTransverseInteriorTransfer W r q y x j s t-kernelReferenceTransfer q s t|≤_ at hh
  rw [show (2*C)*ε=C*(2*ε) by ring]
  exact hh

end NHBandPoisson
