module

public import NHBandPoisson.PaddedPathCorePlacement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Summing the short-path bounds over padded cores costs a fixed
overlap factor, plus the crude estimate on the two boundary strips. -/

@[expose] public section

namespace NHBandPoisson

variable {L M : ℕ}

private theorem firstStrip_card_le (L M : ℕ) :
    (Finset.univ.filter (fun b : Fin L ↦ b.val < M)).card≤M := by
  let S := Finset.univ.filter (fun b : Fin L ↦ b.val < M)
  have hS : S.image Fin.val⊆Finset.range M := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
  have h := Finset.card_le_card hS
  rw [Finset.card_image_of_injective _ Fin.val_injective,Finset.card_range] at h
  exact h

private theorem lastStrip_card_le (L M : ℕ) :
    (Finset.univ.filter (fun b : Fin L ↦ L≤b.val+M)).card≤M := by
  let S := Finset.univ.filter (fun b : Fin L ↦ L≤b.val+M)
  let f (b : Fin L) := b.rev.val
  have hi : Function.Injective f := Fin.val_injective.comp Fin.rev_involutive.injective
  have hS : S.image f⊆Finset.range M := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    have h := (Finset.mem_filter.mp hb).2
    have h' := b.isLt
    apply Finset.mem_range.mpr
    simp only [f,Fin.val_rev]
    omega
  have h := Finset.card_le_card hS
  rw [Finset.card_image_of_injective _ hi,Finset.card_range] at h
  exact h

theorem sum_paddedPathCore_le (hM : 0<M) (hML : M≤L) (F : Fin L → ℝ)
    (G : ∀ j : Fin (paddedPathCoreCount L M), Fin (paddedPathCoreLength L M j.val) → ℝ)
    {C E B : ℝ} (hC : 0≤C) (hE : 0≤E) (hB : 0≤B)
    (hG : ∀ j k, 0≤G j k) (hShort : ∀ j, (∑ k, G j k)≤C*paddedPathCoreLength L M j.val)
    (hBoundary : ∀ b, b.val < M ∨ L≤b.val+M → F b≤B)
    (hCompare : ∀ b, M≤b.val → b.val+M < L →
      F b≤G (paddedPathCoreIndex M b) (paddedPathCoreLocalIndex hM b)+E) :
    (∑ b, F b)≤6*C*L+E*L+2*B*M := by
  let S := Σ j : Fin (paddedPathCoreCount L M), Fin (paddedPathCoreLength L M j.val)
  let e := paddedPathCorePlacement (L := L) hM
  let H (p : S) := G p.1 p.2
  let X (b : Fin L) := if b.val < M then B else 0
  let Y (b : Fin L) := if L≤b.val+M then B else 0
  have hX (b) : 0≤X b := by unfold X; split <;> simp [hB]
  have hY (b) : 0≤Y b := by unfold Y; split <;> simp [hB]
  have hPt (b : Fin L) : F b≤H (e b)+E+X b+Y b := by
    have hH : 0≤H (e b) := hG _ _
    by_cases hL : b.val < M
    · have hb := hBoundary b (Or.inl hL)
      simp only [X,hL,ite_true]
      linarith [hY b]
    · by_cases hR : L≤b.val+M
      · have hb := hBoundary b (Or.inr hR)
        simp only [Y,hR,ite_true]
        linarith [hX b]
      · change F b≤G (paddedPathCoreIndex M b) (paddedPathCoreLocalIndex hM b)+E+X b+Y b
        simp only [X,Y,hL,hR,ite_false,add_zero]
        exact hCompare b (le_of_not_gt hL) (lt_of_not_ge hR)
  have hPlace : (∑ b, H (e b))≤∑ p : S, H p := by
    rw [← Finset.sum_image (paddedPathCorePlacement_injective hM).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ ↦ hG _ _)
  have hTotal : (∑ p : S, H p)≤6*C*L := by
    rw [Fintype.sum_sigma]
    change (∑ j, ∑ k, G j k)≤_
    refine (Finset.sum_le_sum (fun j _ ↦ hShort j)).trans ?_
    refine (Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
      (show (paddedPathCoreLength L M j.val:ℝ)≤(3*M:ℕ) by
        exact_mod_cast paddedPathCoreLength_le L M j.val) hC)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hCast : (paddedPathCoreCount L M:ℝ)*(3*M:ℕ)≤6*(L:ℝ) := by
      exact_mod_cast paddedPathCoreCount_mul_le hML
    have hh := mul_le_mul_of_nonneg_left hCast hC
    linarith only [hh]
  have hBoundarySum (P : Fin L → Prop) [DecidablePred P]
      (hP : (Finset.univ.filter P).card≤M) :
      (∑ b, if P b then B else 0)≤B*M := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hP) hB
  have hSum := Finset.sum_le_sum (fun b (_ : b∈Finset.univ) ↦ hPt b)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  linarith [hPlace.trans hTotal,hBoundarySum _ (firstStrip_card_le L M),
    hBoundarySum _ (lastStrip_card_le L M)]

end NHBandPoisson
