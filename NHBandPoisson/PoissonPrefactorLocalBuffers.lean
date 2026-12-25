module

public import NHBandPoisson.PoissonPrefactorLocalStatement

/-! Local conditioning for a fixed buffer length. The two row estimates
are separated from the choice of the precision and all asymptotic bounds.
The buffer scale U and the width W can vary independently. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n U : ℕ}

private theorem probeFixedBuffer_bad_row {W : ℕ} {q ε : ℝ} {x : KernelFullTable n}
    {e : Fin n} (h : growingDensityTableRightCutBad W q ε x e) :
    kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x e.castSucc) := by
  have he : OpenAdjacent e.castSucc e.succ := Or.inr (Or.inl rfl)
  refine Or.inr ⟨((pathNominalColumnEquiv e.castSucc).symm ⟨e.succ,he⟩).val,?_⟩
  change (W:ℝ)*ε <
    |(pathNominalRow x.2 e.castSucc ((pathNominalColumnEquiv e.castSucc).symm ⟨e.succ,he⟩).val:ℝ) - _|
  rw [pathNominalRow_apply_of_supported he]
  exact h

set_option maxHeartbeats 900000 in
theorem probeFixedBuffer_miss_bound (hW : 2≤W)
    (r : Fin (n+1)) (b : Bool) (κ : OpenPathEdgeAssignment n) (q δ D : ℝ)
    (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hD : 0≤D) (hδW : 12≤δ*(W:ℝ))
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) (E : Finset (Fin n)) (hE : ProbeOuterBuffer U r E)
    (hb : 1 ≤ (W-kernelBalancedLevel W q)/3)
    (hB : 5 ≤ growingDensityPinnedBufferLength U)
    (ε ρ : ℝ) (hε : 0≤ε) (hε' : ε≤2) (hεW : 2≤(W:ℝ)*ε)
    (hCost : ∀ m : ℕ, growingDensityPinnedBufferLength U ≤ m+3 →
      probeBufferPenalty W D ε m ≤ ρ) :
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if probeBufferMiss W q ε E z
      then growingDensityPinnedFixedSignTableProbability W r b κ q y z else 0) ≤
        4*ρ := by
  classical
  let B := growingDensityPinnedBufferLength U
  obtain ⟨l,hn,hr,hMem⟩ := hE
  let a : Fin n := ⟨l,by omega⟩
  let a' : Fin n := ⟨l+1,by omega⟩
  let c : Fin n := ⟨l+B-2,by omega⟩
  let c' : Fin n := ⟨l+B-1,by omega⟩
  let L := ({a,a'} : Finset (Fin n))
  let U := ({c,c'} : Finset (Fin n))
  let S := growingDensityPinnedFeasibleTables W r
  let p := growingDensityPinnedFixedSignTableProbability W r b κ q y
  let cost (z : KernelFullTable n) (e f : Fin n) := if probeBufferEvent W q ε e f z then p z else 0
  have hL (e : Fin n) (he : e∈L) : l≤e.val ∧ e.val≤l+1 := by
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with h|h <;> subst e <;> simp [a,a']
  have hU (f : Fin n) (hf : f∈U) : l+B-2≤f.val ∧ f.val<l+B := by
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with h|h <;> subst f <;> simp only [c,c'] <;> omega
  have hp (z : KernelFullTable n) (hz : z∈S) : 0≤p z :=
    (growingDensityPinnedFixedSignTableProbability_bounds hW r b κ q δ D hq hδ hq' hδW hD y hy z hz).1
  have hP (z : KernelFullTable n) (hz : z∈S) :
      (if probeBufferMiss W q ε E z then p z else 0) ≤ ∑ e∈L,∑ f∈U,cost z e f := by
    have hn (e f) : 0≤cost z e f := by unfold cost; split <;> simp [hp z hz]
    split
    · rename_i hmiss
      obtain ⟨e,he,he'⟩ := probeBuffer_low_pair r z hz a a' rfl
      obtain ⟨f,hf,hf'⟩ := probeBuffer_low_pair r z hz c c' (by simp only [c,c']; omega)
      have hEvent : probeBufferEvent W q ε e f z := by
        refine ⟨⟨he',hf'⟩,?_⟩
        intro i
        have h := mem_growingDensityPinnedWindowBetween.mp i.property
        have h' := (hU f hf).2
        have h'' := (hL e he).1
        let t : Fin n := ⟨i.val.val,by have := f.isLt; omega⟩
        have ht : t.castSucc=i.val := Fin.ext rfl
        rw [← ht]
        apply probeFixedBuffer_bad_row
        exact of_not_not fun hBad ↦ hmiss ⟨t,hMem t (by unfold t; simp; omega)
          (by unfold t; simp; omega),hBad⟩
      rw [show p z=cost z e f by simp [cost,hEvent]]
      exact (Finset.single_le_sum (fun g _ ↦ hn e g) hf).trans
        (Finset.single_le_sum (fun e _ ↦ Finset.sum_nonneg fun f _ ↦ hn e f) he)
    · exact Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun f _ ↦ hn e f
  have hWin (e : Fin n) (he : e∈L) (f : Fin n) (hf : f∈U) :
      (∑ z∈S,cost z e f) ≤ ρ := by
    have h1 := hL e he
    have h2 := hU f hf
    have hr' : r∉growingDensityPinnedWindowBetween e f := by
      rw [mem_growingDensityPinnedWindowBetween]
      omega
    refine (probeBuffer_event_bound hW r b κ q δ D ε hq hδ hq' hD hδW y hy e f
      (by omega) hr' hb hε hε' hεW).trans (hCost _ ?_)
    rw [probeBuffer_card_between]
    omega
  calc
    _ ≤ ∑ z∈S,∑ e∈L,∑ f∈U,cost z e f := Finset.sum_le_sum hP
    _ = ∑ e∈L,∑ f∈U,∑ z∈S,cost z e f := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm
    _ ≤ ∑ _e∈L,∑ _f∈U,ρ :=
      Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ hWin e he f hf
    _ = _ := by
      have ha : a≠a' := by simp [a,a',Fin.ext_iff]
      have hc : c≠c' := by simp only [c,c',ne_eq,Fin.ext_iff]; omega
      simp [L,U,ha,hc]
      ring

theorem probeFixedBuffer_row_bound (hW : 2≤W)
    (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q δ D εCut ε : ℝ)
    (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hD : 0≤D) (hδW : 12≤δ*(W:ℝ))
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) (E F : Finset (Fin n))
    (hE : ProbeOuterBuffer U r E) (hF : ProbeOuterBuffer U r F)
    (i : Fin (n+1)) (hi : ∀ e∈E, ∀ f∈F, i∈growingDensityPinnedWindowBetween e f)
    (η : ℕ) (hLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3)
    (hη : (W:ℝ)*εCut+1≤(η:ℝ))
    (ρ : ℝ) (hMiss : ∀ A, ProbeOuterBuffer U r A →
      (∑ z∈growingDensityPinnedFeasibleTables W r, if probeBufferMiss W q εCut A z
       then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) ≤
          4*ρ)
    (hε : 0≤ε) (hε' : ε≤2) (hεW : 2≤(W:ℝ)*ε) :
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i)
      then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) ≤
      8*ρ +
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
      · let miss (A : Finset (Fin n)) (z : KernelFullTable n) :=
          if probeBufferMiss W q εCut A z then p z else 0
        have hSum (A : Finset (Fin n)) (hA : ProbeOuterBuffer U r A) :
            (∑ z∈S,miss A z) ≤ 4*ρ := hMiss A hA
        have hPoint (z : KernelFullTable n) (hz : z∈S) : loss z ≤ miss E z + miss F z := by
          have h0 := hp z hz
          have hNE (A : Finset (Fin n)) : 0≤miss A z := by unfold miss; split <;> simp [h0]
          by_cases ho : ok z
          · rw [show loss z=0 by simp [loss,ho]]
            exact add_nonneg (hNE _) (hNE _)
          rw [show loss z=p z from ite_eq_left ho]
          by_cases h1 : probeBufferMiss W q εCut E z
          · rw [show miss E z=p z from ite_eq_left h1]
            exact le_add_of_nonneg_right (hNE _)
          · have h2 : probeBufferMiss W q εCut F z := fun hf ↦ ho ⟨of_not_not h1,hf⟩
            rw [show miss F z=p z from ite_eq_left h2]
            exact le_add_of_nonneg_left (hNE _)
        refine (Finset.sum_le_sum hPoint).trans ?_
        rw [Finset.sum_add_distrib]
        exact (add_le_add (hSum E hE) (hSum F hF)).trans_eq (by ring)
      · apply Finset.sum_le_sum
        intro e he
        apply Finset.sum_le_sum
        intro f hf
        exact growingDensityPinnedFixedSignTableProbability_goodCuts_badRow_le hW r transverse κ q δ D
          εCut ε hq hδ hq' hD hδW y hy (growingDensityPinnedWindowBetween e f)
          (growingDensityPinnedWindowBetween_interior e f) ⟨i,hi e he f hf⟩ η hLarge hη hε hε' hεW

end NHBandPoisson

