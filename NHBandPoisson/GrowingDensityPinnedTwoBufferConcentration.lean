module

public import NHBandPoisson.GrowingDensityPinnedWindowUnconditioning

/-! Choose one good cut from each buffer, then sum the unconditioned
window estimates over all possible cut pairs. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

def growingDensityPinnedWindowBetween (e f : Fin n) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i ↦ e.val < i.val ∧ i.val≤f.val)

theorem mem_growingDensityPinnedWindowBetween {e f : Fin n} {i : Fin (n+1)} :
    i∈growingDensityPinnedWindowBetween e f ↔ e.val < i.val ∧ i.val≤f.val := by
  simp [growingDensityPinnedWindowBetween]

theorem growingDensityPinnedWindowBetween_interior (e f : Fin n)
    (i : Fin (n+1)) (hi : i∈growingDensityPinnedWindowBetween e f) : 0 < i.val ∧ i.val < n := by
  have h := mem_growingDensityPinnedWindowBetween.mp hi
  have := f.isLt
  omega

theorem growingDensityPinnedWindowBetween_cut_eq {e f g : Fin n}
    (hg : growingDensityPinnedWindowCut (growingDensityPinnedWindowBetween e f) g) :
    g=e ∨ g=f := by
  rcases hg with ⟨hInc,hcut⟩
  change ¬ (g.castSucc∈growingDensityPinnedWindowBetween e f ∧
    g.succ∈growingDensityPinnedWindowBetween e f) at hcut
  rcases hInc with hl|hr
  · right
    have h := mem_growingDensityPinnedWindowBetween.mp hl
    have hn : ¬ g.val+1≤f.val := fun hh ↦ hcut ⟨hl,
      mem_growingDensityPinnedWindowBetween.mpr ⟨by simpa using Nat.lt_succ_of_lt h.1,hh⟩⟩
    simp only [Fin.val_castSucc] at h
    apply Fin.ext
    omega
  · left
    have h := mem_growingDensityPinnedWindowBetween.mp hr
    have hn : ¬ e.val < g.val := fun hh ↦ hcut ⟨
      mem_growingDensityPinnedWindowBetween.mpr ⟨hh,by simpa using (Nat.le_succ g.val).trans h.2⟩,hr⟩
    simp only [Fin.val_succ] at h
    apply Fin.ext
    omega

theorem growingDensityPinnedFixedSignTableProbability_badRow_le_twoBuffers (hW : 2≤W)
    (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q δ D εCut ε : ℝ)
    (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hD : 0≤D) (hδW : 12≤δ*(W:ℝ))
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) (E F : Finset (Fin n))
    (hE : ∀ e∈E, e.castSucc≠r) (hF : ∀ f∈F, f.castSucc≠r)
    (i : Fin (n+1)) (hi : ∀ e∈E, ∀ f∈F, i∈growingDensityPinnedWindowBetween e f)
    (η : ℕ) (hLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3)
    (hη : (W:ℝ)*εCut+1≤(η:ℝ)) (hεCut : 0≤εCut) (hεCut' : εCut≤2)
    (hε : 0≤ε) (hε' : ε≤2) (hεW : 2≤(W:ℝ)*ε) :
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i)
      then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) ≤
      Real.exp (growingDensityPinnedFixedSignComparisonExponent W n δ D) *
        ((8*Real.exp (-(W:ℝ)*εCut^2/16))^E.card+(8*Real.exp (-(W:ℝ)*εCut^2/16))^F.card) +
      ∑ e∈E,∑ f∈F,
        ((Real.exp (2*D)*(1+3*(W:ℝ)))^(growingDensityPinnedWindowBetween e f).card /
          growingDensityPinnedWindowNormalizerLower W κ q D (growingDensityPinnedWindowBetween e f) η) *
          (8*Real.exp (-(W:ℝ)*ε^2/16)) := by
  classical
  let S := growingDensityPinnedFeasibleTables W r
  let p := growingDensityPinnedFixedSignTableProbability W r transverse κ q y
  let bad (z : KernelFullTable n) := kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i)
  let good (z : KernelFullTable n) (e : Fin n) := ¬growingDensityTableRightCutBad W q εCut z e
  let ok (z : KernelFullTable n) := (∃ e∈E,good z e) ∧ (∃ f∈F,good z f)
  let loss (z : KernelFullTable n) := if ¬ok z then p z else 0
  let cost (z : KernelFullTable n) (e f : Fin n) :=
    if growingDensityPinnedWindowGoodCuts W q εCut (growingDensityPinnedWindowBetween e f) z ∧ bad z
    then p z else 0
  have hp (z : KernelFullTable n) (hz : z∈S) : 0≤p z :=
    (growingDensityPinnedFixedSignTableProbability_bounds hW r transverse κ q δ D hq hδ hq'
      hδW hD y hy z hz).1
  have hBound (z : KernelFullTable n) (hz : z∈S) :
      (if bad z then p z else 0)≤loss z+∑ e∈E,∑ f∈F,cost z e f := by
    have hn (e f : Fin n) : 0≤cost z e f := by unfold cost; split <;> simp [hp z hz]
    have hsum : 0≤∑ e∈E,∑ f∈F,cost z e f :=
      Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun f _ ↦ hn e f
    by_cases hb : bad z
    · by_cases hok : ok z
      · obtain ⟨⟨e,he,hge⟩,⟨f,hf,hgf⟩⟩ := hok.1,hok.2
        have hGood : growingDensityPinnedWindowGoodCuts W q εCut (growingDensityPinnedWindowBetween e f) z := by
          intro g hg
          rcases growingDensityPinnedWindowBetween_cut_eq hg with h|h
          · subst g; exact hge
          · subst g; exact hgf
        have h0 : cost z e f=p z := by simp [cost,hGood,hb]
        rw [ite_eq_left hb,show loss z=0 by simp [loss,hok],zero_add,← h0]
        exact (Finset.single_le_sum (fun u _ ↦ hn e u) hf).trans
          (Finset.single_le_sum (fun e _ ↦ Finset.sum_nonneg fun f _ ↦ hn e f) he)
      · rw [ite_eq_left hb,show loss z=p z by simp [loss,hok]]
        exact le_add_of_nonneg_right hsum
    · rw [ite_eq_right hb]
      exact add_nonneg (by unfold loss; split <;> simp [hp z hz]) hsum
  calc
    _ ≤ ∑ z∈S,(loss z+∑ e∈E,∑ f∈F,cost z e f) := Finset.sum_le_sum hBound
    _ = (∑ z∈S,loss z) + ∑ e∈E,∑ f∈F,∑ z∈S,cost z e f := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s:=S) (t:=E)]
      congr 1
      exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm
    _ ≤ _ := by
      apply add_le_add
      · exact growingDensityPinnedFixedSignTable_no_two_good_cuts_le hW r transverse κ q δ D εCut
          hq hδ hq' hδW hD y hy E F hE hF hεCut hεCut'
      · apply Finset.sum_le_sum
        intro e he
        apply Finset.sum_le_sum
        intro f hf
        exact growingDensityPinnedFixedSignTableProbability_goodCuts_badRow_le hW r transverse κ q δ D
          εCut ε hq hδ hq' hD hδW y hy (growingDensityPinnedWindowBetween e f)
          (growingDensityPinnedWindowBetween_interior e f) ⟨i,hi e he f hf⟩ η hLarge hη hε hε' hεW

end NHBandPoisson
