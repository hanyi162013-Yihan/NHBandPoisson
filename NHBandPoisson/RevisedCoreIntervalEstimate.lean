module

public import NHBandPoisson.RevisedCoreArcGeometry

/-! Step 2 on the two actual arcs of Step 3. Evaluation on the exterior
arc uses the reversed order of the two boundary windows. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

open RevisedCoreArc

variable {W n r : ℕ}

theorem revisedCore_inner_evaluation (hW : 1 ≤ W) (hn : n ≤ W^2) (hr : W ≤ r)
    (hr' : 2 ≤ r) (a b k : Fin n) (ha : 0 < a.val) (hb : b.val+1 < n)
    (hk : a.val+r ≤ k.val) (hk' : k.val+r ≤ b.val) (w : ℂ) (ε B : ℝ)
    (h : ∀ m : ℕ, W ≤ m → m ≤ W^2 → ∀ hm : 2 ≤ m, ∀ j : Fin m,
      r ≤ j.val → j.val+r < m → ∀ t,
      RevisedCoreEvaluation (openMatrixLaw W m) W (revisedCoreEndMap hm j w t) ε B) :
    RevisedCoreEvaluationOn (openMatrixLaw W n) (Function.Embedding.refl _)
      (revisedCoreInnerRows a b) a b k w ε B := by
  let m := b.val-a.val+1
  have hm : 2 ≤ m := by unfold m; omega
  have hs : a.val+m ≤ n := by unfold m; omega
  let j : Fin m := ⟨k.val-a.val,by unfold m; omega⟩
  have hj : r ≤ j.val := by unfold j; simp only; omega
  have hj' : j.val+r < m := by unfold j m; simp only; omega
  have h' := h m (by omega) (by omega) hm j hj hj'
  refine (path a.val hs).evaluate (full n) hW hm (revisedCoreInnerRows a b) ?_
    a b k j ?_ ?_ ?_ ?_ ?_ ?_ w ε B h'
  · intro i hi
    change a.val < ((path a.val hs).block i).val ∧ ((path a.val hs).block i).val < b.val
    rw [path_val]
    unfold revisedCoreEnd at hi
    unfold m at i hi
    omega
  · unfold revisedCoreEnd; omega
  · unfold revisedCoreEnd; omega
  · unfold revisedCoreEnd; omega
  · apply Fin.ext
    change a.val+0 = a.val
    omega
  · apply Fin.ext
    change a.val+(m-1) = b.val
    unfold m
    omega
  · apply Fin.ext
    change a.val+(k.val-a.val) = k.val
    omega

set_option maxHeartbeats 700000 in
theorem revisedCore_outer_evaluation (hW : 1 ≤ W) (hr : W ≤ r) (hr' : 2 ≤ r)
    (a b k : Fin n) (ha : 0 < a.val) (hab : a.val < b.val) (hb : b.val+1 < n)
    (hk : r ≤ k.val) (hk' : k.val+r < n) (hgap : k.val+r ≤ a.val ∨ b.val+r ≤ k.val)
    (w : ℂ) (ε B : ℝ)
    (h : ∀ m : ℕ, W ≤ m → m ≤ W^2 → ∀ hm : 2 ≤ m, ∀ j : Fin m,
      r ≤ j.val → j.val+r < m → ∀ t,
      RevisedCoreEvaluation (openMatrixLaw W m) W (revisedCoreEndMap hm j w t) ε B)
    (L s : ℕ) (hs : s+n ≤ L) (hL : L ≤ W^2) :
    RevisedCoreEvaluationOn (matrixLaw W L) (boxIntervalSiteEmbedding W s hs)
      (revisedCoreOuterRows L s a b) a b k w ε B := by
  let : NeZero L := ⟨by omega⟩
  let m := L-b.val+a.val+1
  have hm : 2 ≤ m := by unfold m; omega
  have hm' : m ≤ L := by unfold m; omega
  let x : Fin L := ⟨s+b.val,by omega⟩
  let j : Fin m := ⟨if b.val ≤ k.val then k.val-b.val else L-b.val+k.val,
    by unfold m; split <;> omega⟩
  have hj : r ≤ j.val := by unfold j; simp only; split <;> omega
  have hj' : j.val+r < m := by unfold j m; simp only; split <;> omega
  have h' := h m (by omega) (by omega) hm j hj hj'
  apply RevisedCoreEvaluationOn.swap
  refine (cyclic x hm').evaluate (periodic s hs) hW hm (revisedCoreOuterRows L s a b) ?_
    b a k j ?_ ?_ ?_ ?_ ?_ ?_ w ε B h'
  · intro i hi
    change ((cyclic x hm').block i).val < s+a.val ∨ s+b.val < ((cyclic x hm').block i).val
    rw [cyclic_val]
    unfold revisedCoreEnd at hi
    have hm₀ : m = L-b.val+a.val+1 := rfl
    have hx : x.val = s+b.val := rfl
    split <;> omega
  · unfold revisedCoreEnd; omega
  · unfold revisedCoreEnd; omega
  · unfold revisedCoreEnd; omega
  · apply Fin.ext
    rw [cyclic_val,periodic_val]
    change (if L ≤ 0+(s+b.val) then 0+(s+b.val)-L else 0+(s+b.val)) = s+b.val
    split <;> omega
  · apply Fin.ext
    rw [cyclic_val,periodic_val]
    change (if L ≤ m-1+(s+b.val) then m-1+(s+b.val)-L else m-1+(s+b.val)) = s+a.val
    unfold m
    split <;> omega
  · apply Fin.ext
    rw [cyclic_val,periodic_val]
    unfold j x
    simp only
    split_ifs <;> omega

theorem revisedCoreIntervalEstimate_of_endDecay (h : RevisedCoreEndDecay) :
    RevisedCoreIntervalEstimate := by
  intro δ hδ hδ'
  obtain ⟨d,hd,B,hB,M,hM⟩ := h δ hδ hδ'
  refine ⟨d,hd,B,hB,max 1 M,?_⟩
  intro W n r hw hW _ hn hr hr' w hw' a b k ha hab hb ε
  have hrW : W ≤ r := (Nat.le_mul_of_pos_left W (le_max_left 1 M)).trans hr
  have h' (m : ℕ) (hm : W ≤ m) (hm' : m ≤ W^2) (hm₂ : 2 ≤ m) :=
    hM W m r ((le_max_right 1 M).trans hw) hW hm hm' hm₂ hr' w hw'
  exact ⟨fun hk hk' ↦ revisedCore_inner_evaluation hW hn hrW hr' a b k ha hb hk hk' w ε B h',
    fun hk hk' hgap ↦ revisedCore_outer_evaluation hW hrW hr' a b k ha hab hb hk hk' hgap w ε B h'⟩

theorem revisedCoreIntervalEstimate_of_endpointRatio (h : RevisedCoreEndpointRatio) :
    RevisedCoreIntervalEstimate :=
  revisedCoreIntervalEstimate_of_endDecay
    (revisedCoreEndDecay_of_endpoint (revisedCoreEndpointColumn_of_ratio h))

theorem poissonNearColumnDecay_of_revisedCore_ratios (hRatio : PoissonOpenRatioDecay)
    (hDir : RevisedCoreDirectionEstimate) (hEnd : RevisedCoreEndpointRatio) :
    PoissonNearColumnDecay :=
  poissonNearColumnDecay_of_revisedCore_local hRatio hDir
    (revisedCoreIntervalEstimate_of_endpointRatio hEnd)

end NHBandPoisson
