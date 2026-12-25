module

public import NHBandPoisson.RevisedCoreTailOn

/-! Transfer the open-chain probability estimate to the two embedded
arcs. Each evaluation is obtained by pulling back an interior operator
and selecting the coordinates of the relevant windows. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set

namespace NHBandPoisson

variable {W L n m : ℕ} {Q : Fin L → Fin L → Prop}

namespace RevisedCoreArc

set_option maxHeartbeats 760000 in
theorem evaluateTail [DecidableRel Q] (A : RevisedCoreArc Q m) (F : RevisedCoreArc Q n)
    (hW : 0 < W) (hm : 2 ≤ m) (S : Set (Fin L))
    (hS : ∀ i, ¬ revisedCoreEnd i → A.block i ∈ S)
    (a b k : Fin n) (j : Fin m) (ha : ¬ revisedCoreEnd a) (hb : ¬ revisedCoreEnd b)
    (hj : ¬ revisedCoreEnd j)
    (he₀ : A.block (revisedCoreEndBlock hm 0) = F.block a)
    (he₁ : A.block (revisedCoreEndBlock hm 1) = F.block b)
    (hek : A.block j = F.block k)
    (w : ℂ) (ε B : ℝ)
    (h : ∀ t, RevisedCoreTail (openMatrixLaw W m) W (revisedCoreEndMap hm j w t) ε B) :
    RevisedCoreTailOn (revisedCoreAmbientLaw W Q) (F.site W) S a b k w ε B := by
  obtain ⟨r,hr⟩ := A.window F j k hj hek
    (Function.Embedding.subtype (fun i : Site W n ↦ OpenAdjacent k i.1)) (fun i ↦ i.property)
  obtain ⟨c,hc⟩ := A.pair F W hm 0 a ha he₀
  obtain ⟨d,hd⟩ := A.pair F W hm 1 b hb he₁
  let T (t : Fin 2) := revisedCoreEndMap (W:=W) hm j w t ∘ A.pull
  have ht (t : Fin 2) : RevisedCoreUsesRows S (T t) :=
    A.uses hS (revisedCoreEndMap_uses hm j w t)
  have hp := A.preserving W
  refine ⟨fun X ↦ revisedCorePad r c (T 0 X),fun X ↦ revisedCorePad r d (T 1 X),
    fun X Y hXY ↦ congrArg _ (ht 0 X Y hXY),fun X Y hXY ↦ congrArg _ (ht 1 X Y hXY),
    ((h 0).comp hp).pad r c,((h 1).comp hp).pad r d,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae (ae_revisedCoreEndMap_eq hW hm j w),
    A.ae_pull_eq W w] with X hX he
  intro v hv
  have hsol := hX (v ∘ A.site W) (fun i hi ↦
    (he i hi v).trans (hv (A.site W i) (hS i.1 hi)))
  have h₀ : (fun p : RevisedCoreIndex W a ↦ (v ∘ F.site W) p.val) ∘ c =
      (v ∘ A.site W) ∘ revisedCorePair W hm 0 :=
    funext fun i ↦ congrArg v (hc i)
  have h₁ : (fun p : RevisedCoreIndex W b ↦ (v ∘ F.site W) p.val) ∘ d =
      (v ∘ A.site W) ∘ revisedCorePair W hm 1 :=
    funext fun i ↦ congrArg v (hd i)
  apply PiLp.ext
  intro i
  rw [PiLp.add_apply,revisedCoreWindow,revisedCoreWindow,revisedCoreWindow,
    revisedCorePad_apply,revisedCorePad_apply,h₀,h₁]
  change v (F.site W i.val) = _
  rw [← show A.site W (r i).val = F.site W i.val from hr i]
  exact congrArg (fun y ↦ y (r i)) hsol

end RevisedCoreArc

theorem RevisedCoreTailOn.swap {μ : Measure (BandMatrix W L)} {e : Site W n ↪ Site W L}
    {S : Set (Fin L)} {a b k : Fin n} {w : ℂ} {ε B : ℝ}
    (h : RevisedCoreTailOn μ e S a b k w ε B) :
    RevisedCoreTailOn μ e S b a k w ε B := by
  obtain ⟨A,D,ha,hd,hA,hD,hsol⟩ := h
  refine ⟨D,A,hd,ha,hD,hA,?_⟩
  filter_upwards [hsol] with X hX
  exact fun v hv ↦ (hX v hv).trans (add_comm _ _)

def RevisedCoreIntervalTail : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ B ≥ 0, ∃ M : ℕ,
    ∀ W n r : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → M*W ≤ r → 2 ≤ r →
    ∀ w ∈ bulk δ, ∀ a b k : Fin n, 0 < a.val → a.val < b.val → b.val+1 < n →
    let ε := revisedCoreTolerance W r d
    (a.val+r ≤ k.val → k.val+r ≤ b.val →
      RevisedCoreTailOn (openMatrixLaw W n) (Function.Embedding.refl _)
        (revisedCoreInnerRows a b) a b k w ε B) ∧
    (r ≤ k.val → k.val+r < n → (k.val+r ≤ a.val ∨ b.val+r ≤ k.val) →
      ∀ L s : ℕ, ∀ h : s+n ≤ L, L ≤ W^2 →
        RevisedCoreTailOn (matrixLaw W L) (boxIntervalSiteEmbedding W s h)
          (revisedCoreOuterRows L s a b) a b k w ε B)

open RevisedCoreArc

variable {r : ℕ}

theorem revisedCore_inner_tail (hW : 1 ≤ W) (hn : n ≤ W^2) (hr : W ≤ r)
    (hr' : 2 ≤ r) (a b k : Fin n) (ha : 0 < a.val) (hb : b.val+1 < n)
    (hk : a.val+r ≤ k.val) (hk' : k.val+r ≤ b.val) (w : ℂ) (ε B : ℝ)
    (h : ∀ m : ℕ, W ≤ m → m ≤ W^2 → ∀ hm : 2 ≤ m, ∀ j : Fin m,
      r ≤ j.val → j.val+r < m → ∀ t,
      RevisedCoreTail (openMatrixLaw W m) W (revisedCoreEndMap hm j w t) ε B) :
    RevisedCoreTailOn (openMatrixLaw W n) (Function.Embedding.refl _)
      (revisedCoreInnerRows a b) a b k w ε B := by
  let m := b.val-a.val+1
  have hm : 2 ≤ m := by unfold m; omega
  have hs : a.val+m ≤ n := by unfold m; omega
  let j : Fin m := ⟨k.val-a.val,by unfold m; omega⟩
  have hj : r ≤ j.val := by unfold j; simp only; omega
  have hj' : j.val+r < m := by unfold j m; simp only; omega
  have h' := h m (by omega) (by omega) hm j hj hj'
  refine (path a.val hs).evaluateTail (full n) hW hm (revisedCoreInnerRows a b) ?_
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
theorem revisedCore_outer_tail (hW : 1 ≤ W) (hr : W ≤ r) (hr' : 2 ≤ r)
    (a b k : Fin n) (ha : 0 < a.val) (hab : a.val < b.val) (hb : b.val+1 < n)
    (hk : r ≤ k.val) (hk' : k.val+r < n) (hgap : k.val+r ≤ a.val ∨ b.val+r ≤ k.val)
    (w : ℂ) (ε B : ℝ)
    (h : ∀ m : ℕ, W ≤ m → m ≤ W^2 → ∀ hm : 2 ≤ m, ∀ j : Fin m,
      r ≤ j.val → j.val+r < m → ∀ t,
      RevisedCoreTail (openMatrixLaw W m) W (revisedCoreEndMap hm j w t) ε B)
    (L s : ℕ) (hs : s+n ≤ L) (hL : L ≤ W^2) :
    RevisedCoreTailOn (matrixLaw W L) (boxIntervalSiteEmbedding W s hs)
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
  apply RevisedCoreTailOn.swap
  refine (cyclic x hm').evaluateTail (periodic s hs) hW hm (revisedCoreOuterRows L s a b) ?_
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

theorem revisedCoreIntervalTail_of_endDecay (h : RevisedCoreEndTailDecay) :
    RevisedCoreIntervalTail := by
  intro δ hδ hδ'
  obtain ⟨d,hd,B,hB,M,hM⟩ := h δ hδ hδ'
  refine ⟨d,hd,B,hB,max 1 M,?_⟩
  intro W n r hw hW _ hn hr hr' w hw' a b k ha hab hb ε
  have hrW : W ≤ r := (Nat.le_mul_of_pos_left W (le_max_left 1 M)).trans hr
  have h' (m : ℕ) (hm : W ≤ m) (hm' : m ≤ W^2) (hm₂ : 2 ≤ m) :=
    hM W m r ((le_max_right 1 M).trans hw) hW hm hm' hm₂ hr' w hw'
  exact ⟨fun hk hk' ↦ revisedCore_inner_tail hW hn hrW hr' a b k ha hb hk hk' w ε B h',
    fun hk hk' hgap ↦ revisedCore_outer_tail hW hrW hr' a b k ha hab hb hk hk' hgap w ε B h'⟩

theorem revisedCore_interval_tail : RevisedCoreIntervalTail :=
  revisedCoreIntervalTail_of_endDecay revisedCore_end_tail_decay

end NHBandPoisson
