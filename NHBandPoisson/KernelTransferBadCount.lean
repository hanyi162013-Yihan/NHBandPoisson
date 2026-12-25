module

public import NHBandPoisson.KernelTableDrift
public import NHBandPoisson.KernelReferenceTableBadMoment

/-! Every bad transfer factor touches an atypical row, a large incident
increment, or the terminal endpoint. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W n m : ℕ}

theorem kernelGoodReferenceRow_controls (hW : 0 < W) (q ε : ℝ) (x : KernelFullTable n)
    (hx : x ∈ kernelFeasibleTables W n) (b : Fin (n+1)) (h0 : b≠0) (hN : b≠Fin.last n)
    (hGood : !(kernelReferenceBadFlag W q ε b (kernelReferenceRowsOfTable x b))) :
    |(kernelFullRowCapacity W x.1 b : ℝ)/W-(1-q)|≤ε ∧
      ∀ j, |(pathNominalRow x.2 b j : ℝ)/W-(1-q)/3|≤ε := by
  have hWp : (0 : ℝ) < W := by exact_mod_cast hW
  have hF := (mem_kernelAllForcedProfiles hW x.1).mp (Finset.mem_sigma.mp hx).1 b
  have hL : x.1 b ≤ W := by omega
  have hBad : ¬ kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x b) := by
    simpa [kernelReferenceBadFlag,h0,hN] using hGood
  have hA : |(x.1 b : ℝ)-(W : ℝ)*q| ≤ (W : ℝ)*ε := by
    apply le_of_not_gt
    exact fun h ↦ hBad (Or.inl h)
  have hB (j : Fin 3) : |(pathNominalRow x.2 b j : ℝ)-(W : ℝ)*(1-q)/3|≤(W : ℝ)*ε := by
    apply le_of_not_gt
    exact fun h ↦ hBad (Or.inr ⟨j,h⟩)
  constructor
  · unfold kernelFullRowCapacity
    rw [ite_eq_right hN,Nat.sub_zero,Nat.cast_sub hL,
      show ((W : ℝ)-(x.1 b : ℝ))/W-(1-q) = -((x.1 b : ℝ)-(W : ℝ)*q)/W by field_simp; ring,
      abs_div,abs_neg,abs_of_nonneg hWp.le,div_le_iff₀ hWp,mul_comm ε]
    exact hA
  · intro j
    rw [show ((pathNominalRow x.2 b j : ℝ)/W-(1-q)/3) =
      ((pathNominalRow x.2 b j : ℝ)-(W : ℝ)*(1-q)/3)/W by field_simp,
      abs_div,abs_of_nonneg hWp.le,div_le_iff₀ hWp,mul_comm ε]
    exact hB j

theorem pathNominalRow_center (B : Fin (n+1) → Fin (n+1) → ℕ) (b : Fin (n+1)) :
    pathNominalRow B b 1 = B b b := by simp [pathNominalRow,pathNominalColumn]

theorem pathNominalRow_prev (B : Fin (n+1) → Fin (n+1) → ℕ) (e : Fin n) :
    pathNominalRow B e.succ 0 = B e.succ e.castSucc := by
  have h0 : (0 : Fin 3) ∈ openPathSlots e.succ := by simp [openPathSlots]
  rw [pathNominalRow,ite_eq_left h0]
  congr 1

theorem transferVertex_ne_start (j : Fin m) : (j.succ.castSucc : Fin (m+2)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this

theorem transferNextVertex_ne_start (j : Fin m) : (j.succ.succ : Fin (m+2)) ≠ 0 :=
  Fin.succ_ne_zero _

theorem transferNextVertex_injective (m : ℕ) :
    Function.Injective (fun j : Fin m ↦ j.succ.succ) :=
  (Fin.succ_injective _).comp (Fin.succ_injective _)

theorem transferVertex_injective (m : ℕ) :
    Function.Injective (fun j : Fin m ↦ j.succ.castSucc) :=
  (Fin.castSucc_injective _).comp (Fin.succ_injective _)

private theorem not_of_indicator_lt_one {p : Prop} [Decidable p]
    (h : (if p then (1 : ℝ) else 0)<1) : ¬p := by
  intro hp
  rw [ite_eq_left hp] at h
  exact (lt_irrefl _) h

private theorem sum_countP_ofFn {α : Type*} {m : ℕ} (p : α → Bool) (f : Fin m → α) :
    (List.ofFn f).countP p = ∑ j : Fin m, if p (f j) then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.countP_cons,Fin.sum_univ_succ,ih,add_comm]

private theorem sum_nonneg_comp_injective_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : β → ℝ) (hf : ∀ b, 0≤f b) (g : α → β) (hg : Function.Injective g) :
    (∑ a : α, f (g a)) ≤ ∑ b : β, f b := by
  rw [← Finset.sum_image (f := f) (fun a _ b _ h ↦ hg h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ ↦ hf b)

noncomputable def kernelLargeIncrementCount (η : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ e, if η < |y e| then 1 else 0

/-- One atypical row or one large increment can affect at most two transfer
factors. The matrix touching the terminal row costs at most one more. -/
theorem kernelTableBadTransferCount_le {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ≤1) (hε : 0 < ε) :
    ∃ η > 0, η≤2 ∧ ∀ (W : ℕ) (q : ℝ) (_hW : 0 < W) (_hq : 0 ≤ q) (_hq' : q≤1-δ)
      (m : ℕ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)),
      x ∈ kernelFeasibleTables W (m+1) →
      (kernelTableBadTransferCount W δ q ε y x : ℝ) ≤
        1+2*kernelReferenceTableBadCount W q η x+2*kernelLargeIncrementCount η y := by
  obtain ⟨η,hη,hη',hNear⟩ := kernelGoodTransferFactor_of_near hδ hδ' hε
  have hη2 : η≤2 := hη'.trans ((min_le_left _ _).trans (by norm_num))
  refine ⟨η,hη,hη2,?_⟩
  intro W q hW hq hq' m y x hx
  let F := kernelTableTransferFactor W q ε y x
  let R (b : Fin (m+2)) : ℝ :=
    if kernelReferenceBadFlag W q η b (kernelReferenceRowsOfTable x b) then 1 else 0
  let Y (e : Fin (m+1)) : ℝ := if η < |y e| then 1 else 0
  let E (b : Fin (m+2)) : ℝ := if b=Fin.last (m+1) then 1 else 0
  let B (j : Fin m) : ℝ := if kernelGoodTransferFactor δ q ε (F j) then 0 else 1
  have hR (b : Fin (m+2)) : 0≤R b := by unfold R; split <;> norm_num
  have hY (e : Fin (m+1)) : 0≤Y e := by unfold Y; split <;> norm_num
  have hE (b : Fin (m+2)) : 0≤E b := by unfold E; split <;> norm_num
  have hg (j : Fin m)
      (hjEnd : j.succ.succ≠Fin.last (m+1))
      (hj0 : !(kernelReferenceBadFlag W q η j.succ.castSucc (kernelReferenceRowsOfTable x j.succ.castSucc)))
      (hj1 : !(kernelReferenceBadFlag W q η j.succ.succ (kernelReferenceRowsOfTable x j.succ.succ)))
      (hy0 : |y j.castSucc|≤η) (hy1 : |y j.succ|≤η) : kernelGoodTransferFactor δ q ε (F j) := by
    have hc := kernelGoodReferenceRow_controls hW q η x hx j.succ.castSucc (transferVertex_ne_start j)
      (pathBond_castSucc_ne_last _) hj0
    have hc' := kernelGoodReferenceRow_controls hW q η x hx j.succ.succ (transferNextVertex_ne_start j)
      hjEnd hj1
    have hPlus := hc.2 1
    rw [pathNominalRow_center] at hPlus
    have hMinus := hc'.2 0
    rw [pathNominalRow_prev] at hMinus
    exact hNear W _ q _ _ _ _ hq hq' hc.1 hPlus hMinus (by positivity) (by positivity) hy0 hy1
  have hLocal (j : Fin m) : B j ≤ E j.succ.succ +
      R j.succ.castSucc+R j.succ.succ+Y j.castSucc+Y j.succ := by
    let total := E j.succ.succ+R j.succ.castSucc+R j.succ.succ+Y j.castSucc+Y j.succ
    by_cases hLarge : 1≤total
    · exact (show B j≤1 by unfold B; split <;> norm_num).trans hLarge
    · have ht : total<1 := lt_of_not_ge hLarge
      have h0 := hE j.succ.succ
      have h1 := hR j.succ.castSucc
      have h2 := hR j.succ.succ
      have h3 := hY j.castSucc
      have h4 := hY j.succ
      dsimp only [total] at ht
      have hEnd : j.succ.succ≠Fin.last (m+1) :=
        not_of_indicator_lt_one (show E j.succ.succ<1 by linarith only [ht,h1,h2,h3,h4])
      have hBad0 : ¬kernelReferenceBadFlag W q η j.succ.castSucc (kernelReferenceRowsOfTable x j.succ.castSucc) :=
        not_of_indicator_lt_one (show R j.succ.castSucc<1 by linarith only [ht,h0,h2,h3,h4])
      have hBad1 : ¬kernelReferenceBadFlag W q η j.succ.succ (kernelReferenceRowsOfTable x j.succ.succ) :=
        not_of_indicator_lt_one (show R j.succ.succ<1 by linarith only [ht,h0,h1,h3,h4])
      have hy0 : |y j.castSucc|≤η := le_of_not_gt
        (not_of_indicator_lt_one (show Y j.castSucc<1 by linarith only [ht,h0,h1,h2,h4]))
      have hy1 : |y j.succ|≤η := le_of_not_gt
        (not_of_indicator_lt_one (show Y j.succ<1 by linarith only [ht,h0,h1,h2,h3]))
      have h := hg j hEnd (by simpa using hBad0) (by simpa using hBad1) hy0 hy1
      change B j≤total
      rw [show B j=0 from ite_eq_left h]
      unfold total
      positivity
  have hS : (kernelTableBadTransferCount W δ q ε y x : ℝ) = ∑ j, B j := by
    unfold kernelTableBadTransferCount
    rw [sum_countP_ofFn,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((if !kernelGoodTransferFactor δ q ε (F j) then 1 else 0 : ℕ) : ℝ) = B j
    cases h : kernelGoodTransferFactor δ q ε (F j) <;> simp [B,h]
  have hE' : (∑ b : Fin (m+2), E b)=1 := by simp [E]
  have hS0 := sum_nonneg_comp_injective_le E hE _ (transferNextVertex_injective m)
  have hS1 := sum_nonneg_comp_injective_le R hR _ (transferVertex_injective m)
  have hS2 := sum_nonneg_comp_injective_le R hR _ (transferNextVertex_injective m)
  have hS3 := sum_nonneg_comp_injective_le Y hY _ (Fin.castSucc_injective m)
  have hS4 := sum_nonneg_comp_injective_le Y hY _ (Fin.succ_injective m)
  rw [hE'] at hS0
  rw [hS]
  refine (Finset.sum_le_sum (fun j _ ↦ hLocal j)).trans ?_
  simp only [Finset.sum_add_distrib]
  change _ ≤ 1+2*(∑ b, R b)+2*(∑ e, Y e)
  linarith only [hS0,hS1,hS2,hS3,hS4]

end NHBandPoisson
