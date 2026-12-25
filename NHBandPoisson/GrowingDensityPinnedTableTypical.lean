module

public import NHBandPoisson.GrowingDensityPinnedTableRapidConcentration

/-! Construct the two buffers at distance comparable to the square
root of the width and control all rows between their inner edges. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem exists_growingDensityPinnedTwoBuffers {n B : ℕ} (hB : 0<B) (r : Fin (n+1))
    (hL : 2*B≤r.val) (hR : r.val+2*B≤n) :
    ∃ E F : Finset (Fin n), E.card=B ∧ F.card=B ∧
      (∀ e∈E, e.castSucc≠r) ∧ (∀ f∈F, f.castSucc≠r) ∧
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
  · intro e he h
    have h' := congrArg Fin.val h
    change e.val=r.val at h'
    have := (hE e he).2
    omega
  · intro f hf h
    have h' := congrArg Fin.val h
    change f.val=r.val at h'
    have := (hF f hf).1
    omega
  · intro e he f hf
    have := (hE e he).1
    have := (hF f hf).2
    omega
  · intro i hi hj e he f hf
    exact mem_growingDensityPinnedWindowBetween.mpr ⟨(hE e he).2.trans_le hi,hj.trans (hF f hf).1⟩

def growingDensityPinnedBufferLength (W : ℕ) : ℕ := Nat.floor ((W:ℝ)^((1:ℝ)/2))

theorem eventually_growingDensityPinnedFixedSignTable_anyBadRow_le_all_powers
    (δ D M s : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1) (hD : 0≤D) (hM : 0≤M) :
    ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, ((n+1:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) →
      ∀ (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ),
      0≤q → q≤1-δ → ∀ y : Fin n → ℝ, (∀ e, |y e|≤D) →
      2*growingDensityPinnedBufferLength W≤r.val →
      r.val+2*growingDensityPinnedBufferLength W≤n →
      ∀ T : Finset (Fin (n+1)),
      (∀ i∈T, r.val-growingDensityPinnedBufferLength W ≤ i.val ∧
        i.val ≤ r.val+growingDensityPinnedBufferLength W) →
      (∑ z∈growingDensityPinnedFeasibleTables W r,
        if ∃ i∈T, kernelReferenceRowBad W q ((W:ℝ)^(-(1:ℝ)/20)) (kernelReferenceRowsOfTable z i)
        then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) ≤ (W:ℝ)^s := by
  classical
  have hOne := eventually_growingDensityPinnedFixedSignTable_badRow_le_all_powers δ D M (1/2) 1 4 (s-3)
    hδ hδ₁ hD hM (by norm_num) (by norm_num) (by norm_num)
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hOne,hCast.eventually_ge_atTop (4:ℝ),hCast.eventually_ge_atTop M,
    hCast.eventually_ge_atTop (12/δ)] with W hOne hW hMW hδW
  intro n hPath r transverse κ q hq hq' y hy hLeft hRight T hT
  let w : ℝ := W
  let B := growingDensityPinnedBufferLength W
  let b := w^((1:ℝ)/2)
  have hw : 0<w := by linarith
  have hW₂ : 2≤W := by exact_mod_cast (show (2:ℝ)≤W by linarith)
  have hB₂ : 2≤b := by
    have h4 : (4:ℝ)^((1:ℝ)/2)=2 := by rw [← Real.sqrt_eq_rpow]; norm_num
    exact h4 ▸ Real.rpow_le_rpow (by norm_num : (0:ℝ)≤4) hW (by norm_num : (0:ℝ)≤1/2)
  have hBUp : (B:ℝ)≤b := Nat.floor_le (by positivity)
  have hBLo : (1/2:ℝ)*b≤(B:ℝ) := by
    have h : b<(B:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,hB₂]
  have hB : 0<B := by
    exact_mod_cast (show (0:ℝ)<B by linarith only [hB₂,hBLo])
  obtain ⟨E,F,hECard,hFCard,hE,hF,hWidth,hInside⟩ := exists_growingDensityPinnedTwoBuffers hB r hLeft hRight
  have hWidth' (e : Fin n) (he : e∈E) (f : Fin n) (hf : f∈F) :
      ((f.val-e.val:ℕ):ℝ)≤4*b := by
    have h : ((f.val-e.val:ℕ):ℝ)≤4*(B:ℝ) := by exact_mod_cast hWidth e he f hf
    exact h.trans (mul_le_mul_of_nonneg_left hBUp (by norm_num))
  have hRow (i : Fin (n+1)) (hi : i∈T) :=
    hOne n hPath r transverse κ q hq hq' y hy E F hE hF
      (by rw [hECard]; exact hBLo) (by rw [hFCard]; exact hBLo)
      (by rw [hECard,one_mul]; exact hBUp) (by rw [hFCard,one_mul]; exact hBUp)
      hWidth' i (hInside i (hT i hi).1 (hT i hi).2)
  let S := growingDensityPinnedFeasibleTables W r
  let p := growingDensityPinnedFixedSignTableProbability W r transverse κ q y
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
  have hCard : (T.card:ℝ)≤w^3 := by
    have ht : T.card≤n+1 := (Finset.card_le_card (Finset.subset_univ T)).trans_eq (by simp)
    have ht' : (T.card:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast ht
    have hLog : Real.log w≤w := Real.log_le_self hw.le
    have hMW' : M*w≤w*w := mul_le_mul_of_nonneg_right hMW hw.le
    calc
      _ ≤ M*w*Real.log w := ht'.trans hPath
      _ ≤ M*w*w := mul_le_mul_of_nonneg_left hLog (by positivity)
      _ ≤ w*w*w := mul_le_mul_of_nonneg_right hMW' hw.le
      _ = _ := by ring
  calc
    _ ≤ ∑ z∈S,∑ i∈T,if bad z i then p z else 0 := Finset.sum_le_sum hPoint
    _ = ∑ i∈T,∑ z∈S,if bad z i then p z else 0 := Finset.sum_comm
    _ ≤ ∑ _i∈T,w^(s-3) := Finset.sum_le_sum fun i hi ↦ hRow i hi
    _ = (T.card:ℝ)*w^(s-3) := by simp [nsmul_eq_mul]
    _ ≤ w^3*w^(s-3) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_add hw]; push_cast; congr 1; ring

end NHBandPoisson
