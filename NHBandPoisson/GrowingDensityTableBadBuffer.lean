module

public import NHBandPoisson.KernelReferenceTableBadMoment

/-! A prescribed buffer of bad rightward cells has the product of the
individual row costs under the independent reference weights. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def growingDensityPinnedTableCapacity (W : ℕ) (r : Fin (n+1)) (l : Fin (n+1) → ℕ)
    (i : Fin (n+1)) : ℕ := W-(if i=r then 1 else 0)-l i

noncomputable def growingDensityPinnedFeasibleTables (W : ℕ) (r : Fin (n+1)) : Finset (KernelFullTable n) :=
  (kernelAllForcedProfiles W n).sigma (fun l ↦
    canonicalSupportedTables (growingDensityPinnedTableCapacity W r l)
      (growingDensityPinnedTableCapacity W r l) OpenAdjacent)

def growingDensityPinnedTableReferenceWeight (W : ℕ) (r : Fin (n+1)) (q : ℝ) (x : KernelFullTable n) : ℝ :=
  kernelReferenceTableProduct ((W:ℝ)*q) x.1 (growingDensityPinnedTableCapacity W r x.1) x.2

private theorem growingDensityPinnedTableReferenceWeight_eq_rows (W : ℕ) (r : Fin (n+1))
    (q : ℝ) (x : KernelFullTable n) :
    growingDensityPinnedTableReferenceWeight W r q x =
      ∏ b, kernelReferenceRowWeight W (decide (b=r)) q (kernelReferenceRowsOfTable x b) := by
  unfold growingDensityPinnedTableReferenceWeight kernelReferenceTableProduct
  apply Finset.prod_congr rfl
  intro b _
  unfold kernelReferenceRowWeight kernelReferenceRowsOfTable growingDensityPinnedTableCapacity
  by_cases hb : b=r <;> simp [hb]

private theorem growingDensityPinnedRowsOfTable_mem {W : ℕ} (hW : 0 < W) (r : Fin (n+1))
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r) (b : Fin (n+1)) :
    kernelReferenceRowsOfTable x b ∈ kernelReferenceRowStates W (decide (b=r)) := by
  obtain ⟨hl,hB⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hR,_,hS⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp hB
  apply Finset.mem_sigma.mpr
  constructor
  · have ha := (mem_kernelAllForcedProfiles hW x.1).mp hl b
    apply Finset.mem_range.mpr
    change x.1 b < W
    omega
  · apply (mem_kernelNominalRows _ _).mpr
    change (∑ j, pathNominalRow x.2 b j) = W-(if decide (b=r) then 1 else 0)-x.1 b
    rw [sum_pathNominalRow x.2 b (hS b),hR b]
    unfold growingDensityPinnedTableCapacity
    by_cases hb : b=r <;> simp [hb]

private theorem growingDensityPinnedRowsOfTable_injOn (W : ℕ) (r : Fin (n+1)) :
    Set.InjOn (kernelReferenceRowsOfTable (n:=n)) ↑(growingDensityPinnedFeasibleTables W r) := by
  intro x hx y hy h
  have he (b : Fin (n+1)) : kernelReferenceRowsOfTable x b=kernelReferenceRowsOfTable y b := congrFun h b
  have h1 : x.1=y.1 := funext fun b ↦ congrArg Sigma.fst (he b)
  have hR (b : Fin (n+1)) : pathNominalRow x.2 b=pathNominalRow y.2 b :=
    congrArg (fun u : KernelReferenceRowState ↦ u.2) (he b)
  have hSx := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hx).2 |>.2.2
  have hSy := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hy).2 |>.2.2
  have h2 : x.2=y.2 := by
    funext b j
    by_cases hb : OpenAdjacent b j
    · rw [← pathNominalRow_apply_of_supported (B:=x.2) hb,
        ← pathNominalRow_apply_of_supported (B:=y.2) hb,hR b]
    · rw [hSx b j hb,hSy b j hb]
  exact Sigma.ext h1 (heq_of_eq h2)

def growingDensityTableRightCutBad (W : ℕ) (q ε : ℝ) (x : KernelFullTable n) (e : Fin n) : Prop :=
  (W:ℝ)*ε < |(x.2 e.castSucc e.succ:ℝ)-(W:ℝ)*(1-q)/3|

noncomputable instance (W : ℕ) (q ε : ℝ) (x : KernelFullTable n) (e : Fin n) :
    Decidable (growingDensityTableRightCutBad W q ε x e) := by
  unfold growingDensityTableRightCutBad
  infer_instance

private theorem growingDensityTableRightCutBad_row {W : ℕ} {q ε : ℝ} {x : KernelFullTable n}
    {e : Fin n} (h : growingDensityTableRightCutBad W q ε x e) :
    kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x e.castSucc) := by
  have he : OpenAdjacent e.castSucc e.succ := Or.inr (Or.inl rfl)
  refine Or.inr ⟨((pathNominalColumnEquiv e.castSucc).symm ⟨e.succ,he⟩).val,?_⟩
  change (W:ℝ)*ε <
    |(pathNominalRow x.2 e.castSucc ((pathNominalColumnEquiv e.castSucc).symm ⟨e.succ,he⟩).val:ℝ) - _|
  rw [pathNominalRow_apply_of_supported he]
  exact h

theorem growingDensityPinnedTable_bad_buffer_reference_le {W : ℕ} (hW : 0 < W)
    (r : Fin (n+1)) (E : Finset (Fin n)) (hPin : ∀ e∈E, e.castSucc≠r) (q ε : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 2) :
    (∑ x ∈ growingDensityPinnedFeasibleTables W r,
      if ∀ e∈E, growingDensityTableRightCutBad W q ε x e then
        growingDensityPinnedTableReferenceWeight W r q x else 0) ≤
      (8*Real.exp (-(W:ℝ)*ε^2/16))^E.card := by
  classical
  let S := growingDensityPinnedFeasibleTables W r
  let B := E.image Fin.castSucc
  let rows (i : Fin (n+1)) := kernelReferenceRowStates W (decide (i=r))
  let w (i : Fin (n+1)) := kernelReferenceRowWeight W (decide (i=r)) q
  let bad := kernelReferenceRowBad W q ε
  let Z := S.filter (fun x ↦ ∀ e∈E, growingDensityTableRightCutBad W q ε x e)
  let R (i : Fin (n+1)) := if i∈B then (rows i).filter bad else rows i
  let p := 8*Real.exp (-(W:ℝ)*ε^2/16)
  let G (x : Fin (n+1) → KernelReferenceRowState) := ∏ i,w i (x i)
  have hB : B.card=E.card := Finset.card_image_of_injective E (Fin.castSucc_injective n)
  have hInclude : Z.image kernelReferenceRowsOfTable ⊆ Fintype.piFinset R := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxS,hBad⟩ := Finset.mem_filter.mp hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have he := growingDensityPinnedRowsOfTable_mem hW r x hxS i
    by_cases hi : i∈B
    · rw [show R i=(rows i).filter bad by simp [R,hi]]
      refine Finset.mem_filter.mpr ⟨he,?_⟩
      obtain ⟨e,heE,hei⟩ := Finset.mem_image.mp hi
      rw [← hei]
      exact growingDensityTableRightCutBad_row (hBad e heE)
    · simpa only [R,ite_eq_right hi] using he
  have hRow (i : Fin (n+1)) : (∑ y∈R i,w i y) ≤ if i∈B then p else 1 := by
    by_cases hi : i∈B
    · obtain ⟨e,he,hei⟩ := Finset.mem_image.mp hi
      have hiPin : i≠r := hei ▸ hPin e he
      simp only [R,ite_eq_left hi,rows,Finset.sum_filter,hiPin,decide_false,w,bad,p]
      exact sum_kernelReferenceRowBad_le W q ε hq hq' hε hε'
    · simpa only [R,ite_eq_right hi,rows,w] using
        sum_kernelReferenceRowWeight_le_one W (decide (i=r)) q hq
  calc
    _ = ∑ x∈Z, G (kernelReferenceRowsOfTable x) := by
      rw [show Z=S.filter (fun x ↦ ∀ e∈E, growingDensityTableRightCutBad W q ε x e) by rfl,
        Finset.sum_filter]
      simp only [S,G,w,growingDensityPinnedTableReferenceWeight_eq_rows]
    _ = ∑ y∈Z.image kernelReferenceRowsOfTable,G y := by
      rw [Finset.sum_image ((growingDensityPinnedRowsOfTable_injOn W r).mono
        (show (↑Z : Set (KernelFullTable n)) ⊆ ↑S from Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    _ ≤ ∑ y∈Fintype.piFinset R,G y := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hInclude (fun y _ _ ↦
        Finset.prod_nonneg fun i _ ↦ kernelReferenceRowWeight_nonneg W (decide (i=r)) q hq (y i))
    _ = ∏ i,∑ y∈R i,w i y := (Finset.prod_univ_sum R w).symm
    _ ≤ ∏ i : Fin (n+1),if i∈B then p else 1 := by
      apply Finset.prod_le_prod₀
      · exact fun i _ ↦ Finset.sum_nonneg fun y _ ↦ kernelReferenceRowWeight_nonneg W (decide (i=r)) q hq y
      · exact fun i _ ↦ hRow i
    _ = _ := by rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,hB]

theorem growingDensityPinnedTable_bad_buffer_tilt_le {W : ℕ} (hW : 0 < W)
    (r : Fin (n+1)) (E : Finset (Fin n)) (hPin : ∀ e∈E, e.castSucc≠r) (q ε C : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 2)
    (v : KernelFullTable n → ℝ)
    (hv : ∀ x∈growingDensityPinnedFeasibleTables W r,
      v x ≤ Real.exp C*growingDensityPinnedTableReferenceWeight W r q x) :
    (∑ x ∈ growingDensityPinnedFeasibleTables W r,
      if ∀ e∈E, growingDensityTableRightCutBad W q ε x e then v x else 0) ≤
      Real.exp C*(8*Real.exp (-(W:ℝ)*ε^2/16))^E.card := by
  have h := growingDensityPinnedTable_bad_buffer_reference_le hW r E hPin q ε hq hq' hε hε'
  calc
    _ ≤ ∑ x ∈ growingDensityPinnedFeasibleTables W r,
        Real.exp C*(if ∀ e∈E, growingDensityTableRightCutBad W q ε x e then
          growingDensityPinnedTableReferenceWeight W r q x else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      split_ifs
      · exact hv x hx
      · rw [mul_zero]
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg C)

theorem growingDensityPinnedTable_no_two_good_cuts_le {W : ℕ} (hW : 0 < W)
    (r : Fin (n+1)) (E F : Finset (Fin n)) (hE : ∀ e∈E, e.castSucc≠r)
    (hF : ∀ e∈F, e.castSucc≠r) (q ε C : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 2)
    (v : KernelFullTable n → ℝ)
    (hv₀ : ∀ x∈growingDensityPinnedFeasibleTables W r, 0 ≤ v x)
    (hv : ∀ x∈growingDensityPinnedFeasibleTables W r,
      v x ≤ Real.exp C*growingDensityPinnedTableReferenceWeight W r q x) :
    (∑ x ∈ growingDensityPinnedFeasibleTables W r,
      if ¬ ((∃ e∈E, ¬growingDensityTableRightCutBad W q ε x e) ∧
        (∃ f∈F, ¬growingDensityTableRightCutBad W q ε x f)) then v x else 0) ≤
      Real.exp C*((8*Real.exp (-(W:ℝ)*ε^2/16))^E.card+(8*Real.exp (-(W:ℝ)*ε^2/16))^F.card) := by
  classical
  let B (U : Finset (Fin n)) (x : KernelFullTable n) :=
    if ∀ e∈U, growingDensityTableRightCutBad W q ε x e then v x else 0
  let S := growingDensityPinnedFeasibleTables W r
  have hPoint (x : KernelFullTable n) (hx : x∈S) :
      (if ¬ ((∃ e∈E, ¬growingDensityTableRightCutBad W q ε x e) ∧
        (∃ f∈F, ¬growingDensityTableRightCutBad W q ε x f)) then v x else 0) ≤ B E x+B F x := by
    have h := hv₀ x hx
    have hNo (U : Finset (Fin n)) :
        (¬∃ e∈U, ¬growingDensityTableRightCutBad W q ε x e) ↔
          ∀ e∈U, growingDensityTableRightCutBad W q ε x e := by
      constructor
      · intro hn e he
        by_contra hb
        exact hn ⟨e,he,hb⟩
      · rintro hb ⟨e,he,hn⟩
        exact hn (hb e he)
    simp only [not_and_or,hNo]
    by_cases hEx : ∀ e∈E, growingDensityTableRightCutBad W q ε x e <;>
      by_cases hFx : ∀ e∈F, growingDensityTableRightCutBad W q ε x e
    · rw [ite_eq_left (Or.inl hEx)]
      simp only [B,ite_eq_left hEx,ite_eq_left hFx]
      linarith
    · rw [ite_eq_left (Or.inl hEx)]
      simp only [B,ite_eq_left hEx,ite_eq_right hFx,add_zero,le_refl]
    · rw [ite_eq_left (Or.inr hFx)]
      simp only [B,ite_eq_right hEx,ite_eq_left hFx,zero_add,le_refl]
    · rw [ite_eq_right (not_or.mpr ⟨hEx,hFx⟩)]
      simp only [B,ite_eq_right hEx,ite_eq_right hFx,zero_add,le_refl]
  calc
    _ ≤ ∑ x∈S, (B E x+B F x) := Finset.sum_le_sum hPoint
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (growingDensityPinnedTable_bad_buffer_tilt_le hW r E hE q ε C hq hq' hε hε' v hv)
        (growingDensityPinnedTable_bad_buffer_tilt_le hW r F hF q ε C hq hq' hε hε' v hv)

end NHBandPoisson
