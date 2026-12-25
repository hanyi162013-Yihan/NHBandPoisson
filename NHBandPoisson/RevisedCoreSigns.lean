module

public import NHBandPoisson.RevisedCoreEndpoint

/-! A sign average for the two-end completion. In a common eigenbasis
of the two boundary Gram matrices, the completed Gaussian matrix has
independent symmetric columns. The estimate below applies to their
inverse rows without any uniform integrability assumption. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {J E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def revisedCoreSign (σ : J → Bool) (i : J) : ℂ := if σ i then -1 else 1

def revisedCoreFlip (i : J) : Equiv.Perm (J → Bool) where
  toFun σ := Function.update σ i (!σ i)
  invFun σ := Function.update σ i (!σ i)
  left_inv σ := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]
  right_inv σ := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]

theorem revisedCore_fourth_pair (u v : E) :
    ‖u+v‖^4 + ‖u-v‖^4 ≤ 2 * (‖u‖^4 + 6*‖u‖^2*‖v‖^2 + ‖v‖^4) := by
  have he := parallelogram_law_with_norm ℂ u v
  have hu := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have hv := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  have h : (‖u+v‖^2 - ‖u-v‖^2)^2 ≤ (4*‖u‖*‖v‖)^2 := by
    rw [sq_le_sq,abs_of_nonneg (by positivity : 0 ≤ 4*‖u‖*‖v‖)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hs := congrArg (fun x : ℝ ↦ x^2) he
  linarith

theorem revisedCore_sign_pair (v : J → E) (s : Finset J) (i : J) (hi : i∉s)
    (F : E → ℝ) :
    2 * (∑ σ : J → Bool, F (∑ j ∈ insert i s, revisedCoreSign σ j • v j)) =
    ∑ σ : J → Bool, (F ((∑ j ∈ s, revisedCoreSign σ j • v j) + v i) +
      F ((∑ j ∈ s, revisedCoreSign σ j • v j) - v i)) := by
  let Y (σ : J → Bool) := ∑ j ∈ insert i s, revisedCoreSign σ j • v j
  have he := Equiv.sum_comp (revisedCoreFlip i) (fun σ ↦ F (Y σ))
  change (∑ σ, F (Y (revisedCoreFlip i σ))) = ∑ σ, F (Y σ) at he
  change 2 * (∑ σ, F (Y σ)) = _
  rw [two_mul]
  calc
    _ = ∑ σ, (F (Y σ) + F (Y (revisedCoreFlip i σ))) := by rw [Finset.sum_add_distrib,he]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      have hm : (∑ j ∈ s, revisedCoreSign (revisedCoreFlip i σ) j • v j) =
          ∑ j ∈ s, revisedCoreSign σ j • v j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hn : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [revisedCoreSign,revisedCoreFlip,Function.update_of_ne hn]
      unfold Y
      rw [Finset.sum_insert hi,Finset.sum_insert hi,hm]
      cases h : σ i <;> simp [revisedCoreFlip,revisedCoreSign,h,sub_eq_add_neg,add_comm]

set_option maxHeartbeats 750000 in
theorem revisedCore_sign_moments (v : J → E) (s : Finset J) :
    let N := (Fintype.card (J → Bool):ℝ)
    let T := ∑ j ∈ s, ‖v j‖^2
    let X (σ : J → Bool) := ∑ j ∈ s, revisedCoreSign σ j • v j
    (∑ σ, ‖X σ‖^2) = N*T ∧ (∑ σ, ‖X σ‖^4) ≤ 3*N*T^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    have h₂ := revisedCore_sign_pair v s i hi (fun x ↦ ‖x‖^2)
    simp only [parallelogram_law_with_norm ℂ,← Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ih.1] at h₂
    constructor
    · rw [Finset.sum_insert hi (f := fun j ↦ ‖v j‖^2)]
      linarith
    · have h₄ := revisedCore_sign_pair v s i hi (fun x ↦ ‖x‖^4)
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 2)
      rw [h₄,Finset.sum_insert hi (f := fun j ↦ ‖v j‖^2)]
      refine (Finset.sum_le_sum fun σ _ ↦ revisedCore_fourth_pair
        (∑ j ∈ s, revisedCoreSign σ j • v j) (v i)).trans ?_
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
        ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ih.1]
      linarith [ih.2,show 0 ≤ (Fintype.card (J → Bool):ℝ) * ‖v i‖^4 by positivity]

theorem revisedCore_fourth_truncation {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    8*t^2*x^2 ≤ 32*t^3*x + x^4 := by
  rcases le_total x (4*t) with h|h
  · have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 8*t^2*x by positivity)
    linarith [show 0 ≤ x^4 by positivity]
  · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (sq_nonneg x)
    nlinarith [show 0 ≤ t^3*x by positivity,sq_nonneg (t*x)]

set_option maxHeartbeats 700000 in
theorem revisedCore_sign_lower (v : J → E) :
    (Fintype.card (J → Bool):ℝ) * Real.sqrt (∑ j, ‖v j‖^2) ≤
      8 * ∑ σ : J → Bool, ‖∑ j, revisedCoreSign σ j • v j‖ := by
  let N := (Fintype.card (J → Bool):ℝ)
  let t := Real.sqrt (∑ j, ‖v j‖^2)
  let X (σ : J → Bool) := ∑ j, revisedCoreSign σ j • v j
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs : (∑ j, ‖v j‖^2) = t^2 := (Real.sq_sqrt (by positivity)).symm
  obtain ⟨h₂,h₄⟩ := revisedCore_sign_moments v Finset.univ
  change (∑ σ, ‖X σ‖^2) = N * (∑ j, ‖v j‖^2) at h₂
  change (∑ σ, ‖X σ‖^4) ≤ 3*N*(∑ j, ‖v j‖^2)^2 at h₄
  rw [hs] at h₂ h₄
  have h := Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦
    revisedCore_fourth_truncation (norm_nonneg (X σ)) ht
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h₂] at h
  change N * t ≤ 8 * ∑ σ, ‖X σ‖
  rcases ht.eq_or_lt with he|hp
  · rw [← he,mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*t^3)
  linarith [show 0 ≤ N*t^4 by unfold N; positivity]

end NHBandPoisson
