module

public import NHBandPoisson.PoissonBufferMiss
public import NHBandPoisson.PoissonBranchScore

/-! Two buffers around the tested row. The normalization is local on both
buffers, so no factor involving the total number of rows occurs. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem exists_probe_buffers {n W : ℕ} (r pin : Fin (n+1))
    (B : ℕ) (hBW : B = growingDensityPinnedBufferLength W) (hB : 0<B)
    (hFar : r.val+2*B≤pin.val ∨ pin.val+2*B≤r.val)
    (hL : 2*B≤r.val) (hR : r.val+2*B≤n) :
    ∃ E F : Finset (Fin n), E.card=B ∧ F.card=B ∧
      ProbeOuterBuffer W pin E ∧ ProbeOuterBuffer W pin F ∧
      (∀ e∈E,∀ f∈F,f.val-e.val≤4*B) ∧
      ∀ i : Fin (n+1), r.val-B ≤ i.val → i.val ≤ r.val+B →
        ∀ e∈E,∀ f∈F,i∈growingDensityPinnedWindowBetween e f := by
  let left : Fin B ↪ Fin n :=
    ⟨fun i ↦ ⟨r.val-2*B+i.val,by have := i.isLt; omega⟩,
      fun i j h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let right : Fin B ↪ Fin n :=
    ⟨fun i ↦ ⟨r.val+B+i.val,by have := i.isLt; omega⟩,
      fun i j h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let E := Finset.univ.map left
  let F := Finset.univ.map right
  have hE (e : Fin n) (he : e∈E) : r.val-2*B≤e.val ∧ e.val<r.val-B := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp he
    change r.val-2*B≤r.val-2*B+j.val ∧ r.val-2*B+j.val<r.val-B
    have := j.isLt
    omega
  have hF (f : Fin n) (hf : f∈F) : r.val+B≤f.val ∧ f.val<r.val+2*B := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hf
    change r.val+B≤r.val+B+j.val ∧ r.val+B+j.val<r.val+2*B
    have := j.isLt
    omega
  refine ⟨E,F,by simp [E],by simp [F],?_,?_,?_,?_⟩
  · refine ⟨r.val-2*B,by rw [← hBW]; omega,by rw [← hBW]; omega,?_⟩
    intro e he he'
    rw [← hBW] at he'
    refine Finset.mem_map.mpr ⟨⟨e.val-(r.val-2*B),by omega⟩,Finset.mem_univ _,?_⟩
    exact Fin.ext (show r.val-2*B+(e.val-(r.val-2*B))=e.val by omega)
  · refine ⟨r.val+B,by rw [← hBW]; omega,by rw [← hBW]; omega,?_⟩
    intro f hf hf'
    rw [← hBW] at hf'
    refine Finset.mem_map.mpr ⟨⟨f.val-(r.val+B),by omega⟩,Finset.mem_univ _,?_⟩
    exact Fin.ext (show r.val+B+(f.val-(r.val+B))=f.val by omega)
  · intro e he f hf
    have := (hE e he).1
    have := (hF f hf).2
    omega
  · intro i hi hj e he f hf
    exact mem_growingDensityPinnedWindowBetween.mpr ⟨(hE e he).2.trans_le hi,hj.trans (hF f hf).1⟩

theorem probe_row_two_buffers (hW : 2≤W)
    (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q δ D εCut ε : ℝ)
    (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hD : 0≤D) (hδW : 12≤δ*(W:ℝ))
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) (E F : Finset (Fin n))
    (hE : ProbeOuterBuffer W r E) (hF : ProbeOuterBuffer W r F)
    (i : Fin (n+1)) (hi : ∀ e∈E, ∀ f∈F, i∈growingDensityPinnedWindowBetween e f)
    (η : ℕ) (hLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3)
    (hη : (W:ℝ)*εCut+1≤(η:ℝ))
    (hMiss : ∀ A, ProbeOuterBuffer W r A →
      (∑ z∈growingDensityPinnedFeasibleTables W r, if probeBufferMiss W q εCut A z
       then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) ≤
          4*probeBufferLoss D W)
    (hε : 0≤ε) (hε' : ε≤2) (hεW : 2≤(W:ℝ)*ε) :
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i)
      then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) ≤
      8*probeBufferLoss D W +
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
        have hSum (A : Finset (Fin n)) (hA : ProbeOuterBuffer W r A) :
            (∑ z∈S,miss A z) ≤ 4*probeBufferLoss D W := hMiss A hA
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

