module

public import NHBandPoisson.PoissonBufferScale

/-! Every pair of consecutive cuts contains a flux at most W/2. Choosing one
at either end covers a bad interval by four conditioned window events. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

private theorem growingDensityTableRightCutBad_row {W : ℕ} {q ε : ℝ} {x : KernelFullTable n}
    {e : Fin n} (h : growingDensityTableRightCutBad W q ε x e) :
    kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x e.castSucc) := by
  have he : OpenAdjacent e.castSucc e.succ := Or.inr (Or.inl rfl)
  refine Or.inr ⟨((pathNominalColumnEquiv e.castSucc).symm ⟨e.succ,he⟩).val,?_⟩
  change (W:ℝ)*ε <
    |(pathNominalRow x.2 e.castSucc ((pathNominalColumnEquiv e.castSucc).symm ⟨e.succ,he⟩).val:ℝ) - _|
  rw [pathNominalRow_apply_of_supported he]
  exact h

def ProbeOuterBuffer (W : ℕ) (r : Fin (n+1)) (E : Finset (Fin n)) : Prop :=
  let B := growingDensityPinnedBufferLength W
  ∃ l : ℕ, l+B ≤ n ∧ (r.val≤l ∨ l+B≤r.val) ∧
    ∀ e : Fin n, l≤e.val → e.val<l+B → e∈E

theorem probeBuffer_low_pair (r : Fin (n+1)) (z : KernelFullTable n)
    (hz : z∈growingDensityPinnedFeasibleTables W r) (a b : Fin n)
    (h : a.val+1=b.val) :
    ∃ e ∈ ({a,b} : Finset (Fin n)),z.2 e.castSucc e.succ≤W/2 := by
  obtain ⟨hRow,hCol,hSupp⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hz).2
  have hSym := growingDensityTable_eq_transpose _ z.2 hRow hCol hSupp
  have hv : a.succ=b.castSucc := Fin.ext h
  have hne : a.castSucc ≠ b.succ := by
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_castSucc,Fin.val_succ] at hh
    omega
  have hs : z.2 a.castSucc a.succ + z.2 b.castSucc b.succ ≤ W := by
    rw [hSym a.castSucc a.succ,hv]
    calc
      _ = ∑ j∈({a.castSucc,b.succ} : Finset _),z.2 b.castSucc j := (Finset.sum_pair hne).symm
      _ ≤ ∑ j,z.2 b.castSucc j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ W := by rw [hRow]; exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  by_cases he : z.2 a.castSucc a.succ ≤ W/2
  · exact ⟨a,by simp,he⟩
  · exact ⟨b,by simp,by omega⟩

theorem probeBuffer_card_between (e f : Fin n) :
    (growingDensityPinnedWindowBetween e f).card = f.val-e.val := by
  refine (growingDensityPinnedWindowBetween_card_le e f).antisymm ?_
  let g (i : Fin (f.val-e.val)) : ↥(growingDensityPinnedWindowBetween e f) :=
    ⟨⟨e.val+i.val+1,by have := i.isLt; have := f.isLt; omega⟩,
      mem_growingDensityPinnedWindowBetween.mpr (by
        change e.val<e.val+i.val+1 ∧ e.val+i.val+1 ≤ f.val
        have := i.isLt
        omega)⟩
  have hg : Function.Injective g := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (Nat.succ.inj (congrArg (fun z ↦ z.val.val) h)))
  simpa using Fintype.card_le_of_injective g hg

def probeBufferMiss (W : ℕ) (q ε : ℝ) (E : Finset (Fin n)) (x : KernelFullTable n) : Prop :=
  ¬ ∃ e∈E, ¬growingDensityTableRightCutBad W q ε x e

noncomputable instance (W : ℕ) (q ε : ℝ) (E : Finset (Fin n)) :
    DecidablePred (probeBufferMiss W q ε E) := fun _ ↦ Classical.propDecidable _

set_option maxHeartbeats 900000 in
theorem probeBuffer_miss_bound (hW : 2≤W)
    (r : Fin (n+1)) (b : Bool) (κ : OpenPathEdgeAssignment n) (q δ D : ℝ)
    (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hD : 0≤D) (hδW : 12≤δ*(W:ℝ))
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) (E : Finset (Fin n)) (hE : ProbeOuterBuffer W r E)
    (hb : 1 ≤ (W-kernelBalancedLevel W q)/3)
    (hl : 1≤Real.log W) (hLarge : 32*Real.log 8≤(W:ℝ)^((3:ℝ)/4))
    (hs : 16 ≤ (W:ℝ)^((1:ℝ)/2))
    (hεW : 2≤(W:ℝ)*(W:ℝ)^(-(1:ℝ)/8)) :
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if probeBufferMiss W q ((W:ℝ)^(-(1:ℝ)/8)) E z
      then growingDensityPinnedFixedSignTableProbability W r b κ q y z else 0) ≤
        4*probeBufferLoss D W := by
  classical
  let B := growingDensityPinnedBufferLength W
  obtain ⟨l,hn,hr,hMem⟩ := hE
  have hw : (2:ℝ) ≤ W := by exact_mod_cast hW
  have hB₁ : (B:ℝ)≤(W:ℝ)^((1:ℝ)/2) := Nat.floor_le (by positivity)
  have hB₂ : (W:ℝ)^((1:ℝ)/2)<(B:ℝ)+1 := Nat.lt_floor_add_one _
  have hB : 15 ≤ B := by exact_mod_cast (show (15:ℝ)≤B by linarith only [hs,hB₂])
  have hBW : B ≤ W := by
    have h : (B:ℝ)≤W := hB₁.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤W)
        (by norm_num : (1:ℝ)/2 ≤ 1))
    exact_mod_cast h
  let a : Fin n := ⟨l,by omega⟩
  let a' : Fin n := ⟨l+1,by omega⟩
  let c : Fin n := ⟨l+B-2,by omega⟩
  let c' : Fin n := ⟨l+B-1,by omega⟩
  let L := ({a,a'} : Finset (Fin n))
  let U := ({c,c'} : Finset (Fin n))
  let S := growingDensityPinnedFeasibleTables W r
  let p := growingDensityPinnedFixedSignTableProbability W r b κ q y
  let ε := (W:ℝ)^(-(1:ℝ)/8)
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
        apply growingDensityTableRightCutBad_row
        exact of_not_not fun hBad ↦ hmiss ⟨t,hMem t (by unfold t; simp; omega)
          (by unfold t; simp; omega),hBad⟩
      rw [show p z=cost z e f by simp [cost,hEvent]]
      exact (Finset.single_le_sum (fun g _ ↦ hn e g) hf).trans
        (Finset.single_le_sum (fun e _ ↦ Finset.sum_nonneg fun f _ ↦ hn e f) he)
    · exact Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun f _ ↦ hn e f
  have hWin (e : Fin n) (he : e∈L) (f : Fin n) (hf : f∈U) :
      (∑ z∈S,cost z e f) ≤ probeBufferLoss D W := by
    have h1 := hL e he
    have h2 := hU f hf
    have hr' : r∉growingDensityPinnedWindowBetween e f := by
      rw [mem_growingDensityPinnedWindowBetween]
      omega
    have hε : ε ≤ 2 := (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1:ℝ)≤W)
      (by norm_num : -(1:ℝ)/8 ≤ 0)).trans (by norm_num)
    refine (probeBuffer_event_bound hW r b κ q δ D ε hq hδ hq' hD hδW y hy e f
      (by omega) hr' hb (by unfold ε; positivity) hε hεW).trans ?_
    apply probeBuffer_penalty_scale hw D hD hl hLarge
    · have h3 : B ≤ (growingDensityPinnedWindowBetween e f).card + 3 := by
        rw [probeBuffer_card_between]; omega
      have h4 : (B:ℝ) ≤ ((growingDensityPinnedWindowBetween e f).card:ℝ) + 3 := by exact_mod_cast h3
      linarith only [h4,hB₂,hs]
    · rw [probeBuffer_card_between]; omega
  calc
    _ ≤ ∑ z∈S,∑ e∈L,∑ f∈U,cost z e f := Finset.sum_le_sum hP
    _ = ∑ e∈L,∑ f∈U,∑ z∈S,cost z e f := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm
    _ ≤ ∑ _e∈L,∑ _f∈U,probeBufferLoss D W :=
      Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ hWin e he f hf
    _ = _ := by
      have ha : a≠a' := by simp [a,a',Fin.ext_iff]
      have hc : c≠c' := by simp only [c,c',ne_eq,Fin.ext_iff]; omega
      simp [L,U,ha,hc]
      ring

end NHBandPoisson

