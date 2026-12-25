module

public import NHBandPoisson.RevisedOpenTables
public import NHBandPoisson.PathBoundarySums

/-! Sum over the end layers and the marked insertions. The resulting
error has order η + 1/N for a path of N blocks. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {n L : ℕ}

def active (n L : ℕ) := univ.filter fun i : Fin n ↦ L ≤ pathBondDepth i

theorem active_interval (n L : ℕ) : Interval (active n L) := by
  intro i hi j hj k hik hkj
  simp only [active,mem_filter,mem_univ,true_and,pathBondDepth,le_min_iff] at hi hj ⊢
  omega

theorem active_card (n L : ℕ) : (active n L)ᶜ.card ≤ 2*L := by
  let f (i : Fin n) : ℕ := i.val
  let T := range L ∪ (range L).image (fun j ↦ n-1-j)
  have hsub : (active n L)ᶜ.image f ⊆ T := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hn : ¬ L ≤ min i.val (n-1-i.val) := fun he ↦
      (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,he⟩)
    by_cases h : i.val < L
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_image.mpr ⟨n-1-i.val,mem_range.mpr (by omega),
        show n-1-(n-1-i.val) = i.val by omega⟩)
  rw [← card_image_of_injective _ (show Function.Injective f from Fin.val_injective)]
  exact (card_le_card hsub).trans ((card_union_le ..).trans (by
    rw [two_mul]
    exact add_le_add (card_range L).le (card_image_le.trans (card_range L).le)))

def envelope (η θ F : ℝ) (i : Fin n) := F * (η + θ ^ pathBondDepth i)

theorem envelope_sum {η θ F : ℝ} (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hF : 0 ≤ F) {N : ℝ} (hN : (n:ℝ) ≤ N) (hn : 0 < N)
    {u : Fin n → ℝ} (hu : ∀ i, u i ≤ envelope η θ F i) :
    (∑ i, u i) * N⁻¹ ≤ F * (1+2/(1-θ)) * (η + N⁻¹) := by
  have ht : 0 ≤ 2/(1-θ) := div_nonneg zero_le_two (sub_pos.mpr hθ').le
  calc
    _ ≤ (∑ i : Fin n, envelope η θ F i) * N⁻¹ :=
      mul_le_mul_of_nonneg_right (sum_le_sum (fun i _ ↦ hu i)) (inv_nonneg.mpr hn.le)
    _ = F * (n * η + ∑ i : Fin n, θ ^ pathBondDepth i) * N⁻¹ := by
      simp only [envelope, ← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ F * (N*η + 2/(1-θ)) * N⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hN hη) (sum_pathBondDepth_pow_le n θ hθ hθ')) hF)
        (inv_nonneg.mpr hn.le)
    _ = F * (η + (2/(1-θ))*N⁻¹) := by
      rw [mul_assoc F, add_mul, mul_right_comm N, mul_inv_cancel₀ hn.ne', one_mul]
    _ ≤ _ := by
      rw [mul_assoc F (1+_)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [inv_pos.mpr hn]) hF

def errorConstant (L : ℕ) (δ D F θ : ℝ) :=
  (8/δ^2 + 64*D) * (F * (1+2/(1-θ))) + (2*L)*δ⁻¹

theorem markedError_bound {δ D F θ η : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D)
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hF : 0 ≤ F)
    {τ σ σ' : Fin (n+1) → ℝ} {ε : Fin n → ℝ}
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ envelope η θ F i)
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ envelope η θ F i)
    (hσ : ∀ i, σ i ≤ ((n:ℝ)+1)⁻¹) (hσ' : ∀ i, σ' i ≤ ((n:ℝ)+1)⁻¹) (L : ℕ) :
    markedError (active (n+1) L) δ D τ ε σ σ' ≤
      errorConstant L δ D F θ * (η + ((n:ℝ)+1)⁻¹) := by
  let A := active (n+1) L
  let N := (n:ℝ)+1
  have hn : 0 < N := by unfold N; positivity
  let R := F * (1 + 2/(1-θ)) * (η + N⁻¹)
  have ha : ∑ i ∈ A, 8*τ i/δ^2 * σ i ≤ 8/δ^2 * R := by
    have he := envelope_sum hη hθ hθ' hF (by simp [N] : ((n+1:ℕ):ℝ) ≤ N) hn
      (fun i ↦ (hτ i).2)
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8/δ^2))
    rw [sum_mul,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_)
    · apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (hσ i) (div_nonneg
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (hτ i).1) (sq_nonneg _))).trans_eq
          (by unfold N; ring)
    · intro i _ _
      exact mul_nonneg (by positivity) (mul_nonneg (hτ i).1 (inv_nonneg.mpr hn.le))
  have hb : ∑ i ∈ Aᶜ, δ⁻¹ * σ i ≤ (2*L:ℝ)*δ⁻¹ * (η + N⁻¹) := by
    have hc : (Aᶜ.card:ℝ) ≤ 2*L := by exact_mod_cast active_card (n+1) L
    refine (sum_le_sum (s := Aᶜ) (fun i _ ↦
      mul_le_mul_of_nonneg_left (hσ i) (inv_nonneg.mpr hδ.le))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ δ⁻¹ * N⁻¹)).trans
      (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hη) (by positivity))
  have hc : (∑ e, 32 * ε e * (σ' e.castSucc + σ' e.succ)) ≤ 64 * R := by
    have he := envelope_sum hη hθ hθ' hF (by simp [N] : (n:ℝ) ≤ N) hn
      (fun i ↦ (hε i).2)
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 64))
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro e _
    exact (mul_le_mul_of_nonneg_left (add_le_add (hσ' _) (hσ' _))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (hε e).1)).trans_eq (by unfold N; ring)
  exact (add_le_add (add_le_add ha hb) (mul_le_mul_of_nonneg_left hc hD)).trans_eq
    (by unfold R N errorConstant; ring)

end NHBandPoisson.RevisedOpen
