module

public import NHBandPoisson.JointPathAmplitudeCoordinates
public import Mathlib.Algebra.Order.Chebyshev

/-! At most one edge contributes to an off-diagonal entry and at most
two contribute to a diagonal entry of the path amplitude matrix. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

def pathAmplitudeIncident (i : Fin (n+1)) (e : Fin n) : Prop :=
  i=e.castSucc ∨ i=e.succ

instance (i : Fin (n+1)) (e : Fin n) : Decidable (pathAmplitudeIncident i e) :=
  inferInstanceAs (Decidable (i=e.castSucc ∨ i=e.succ))

theorem pathNormalizedAmplitudeEdge_zero_of_not_incident (u t : Fin (n+1) → ℝ)
    (e : Fin n) (i j : Fin (n+1)) (h : ¬pathAmplitudeIncident i e ∨ ¬pathAmplitudeIncident j e) :
    pathNormalizedAmplitudeEdge u t e i j=0 := by
  rcases h with h | h
  · have hi : i≠e.castSucc ∧ i≠e.succ := not_or.mp h
    simp [pathNormalizedAmplitudeEdge,pathEdgeBalanceMatrix,Matrix.vecMulVec_apply,
      pathEdgeDifferenceVector,hi.1,hi.2]
  · have hj : j≠e.castSucc ∧ j≠e.succ := not_or.mp h
    simp [pathNormalizedAmplitudeEdge,pathEdgeBalanceMatrix,Matrix.vecMulVec_apply,
      pathEdgeDifferenceVector,hj.1,hj.2]

theorem pathAmplitudeIncident_edge_unique_of_offDiagonal {i j : Fin (n+1)} (hne : i≠j)
    {e f : Fin n} (hie : pathAmplitudeIncident i e) (hje : pathAmplitudeIncident j e)
    (hif : pathAmplitudeIncident i f) (hjf : pathAmplitudeIncident j f) : e=f := by
  have h (g : Fin n) (hi : pathAmplitudeIncident i g) (hj : pathAmplitudeIncident j g) :
      min i.val j.val=g.val := by
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact (hne (hi.trans hj.symm)).elim
    · rw [hi,hj,Fin.val_castSucc,Fin.val_succ,min_eq_left (Nat.le_succ _)]
    · rw [hi,hj,Fin.val_castSucc,Fin.val_succ,min_eq_right (Nat.le_succ _)]
    · exact (hne (hi.trans hj.symm)).elim
  exact Fin.ext ((h e hie hje).symm.trans (h f hif hjf))

theorem card_pathAmplitudeIncident_le_two (i : Fin (n+1)) :
    (Finset.univ.filter (pathAmplitudeIncident i)).card≤2 := by
  let S := Finset.univ.filter (pathAmplitudeIncident i)
  let f (e : S) : Bool := decide (i=e.val.castSucc)
  have hf : Function.Injective f := by
    intro e g he
    have he' : pathAmplitudeIncident i e.val := (Finset.mem_filter.mp e.property).2
    have hg' : pathAmplitudeIncident i g.val := (Finset.mem_filter.mp g.property).2
    apply Subtype.ext
    by_cases h : i=e.val.castSucc
    · have h' : i=g.val.castSucc := by simpa only [f,decide_eq_true h,eq_comm,true_eq_decide_iff] using he
      exact Fin.castSucc_injective _ (h.symm.trans h')
    · have h' : i≠g.val.castSucc := by
        intro hg
        simp only [f,decide_eq_false h,decide_eq_true hg] at he
        exact Bool.noConfusion he
      exact Fin.succ_injective _ ((he'.resolve_left h).symm.trans (hg'.resolve_left h'))
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_bool,S] using h

noncomputable def pathAmplitudeExpansion (u t : Fin (n+1) → ℝ) (y : Fin n → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  ∑ e, y e • pathNormalizedAmplitudeEdge u t e

theorem pathAmplitudeExpansion_apply (u t : Fin (n+1) → ℝ) (y : Fin n → ℂ)
    (i j : Fin (n+1)) :
    pathAmplitudeExpansion u t y i j=∑ e, y e*pathNormalizedAmplitudeEdge u t e i j := by
  simp only [pathAmplitudeExpansion,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem sq_norm_pathAmplitudeExpansion_offDiag (u t : Fin (n+1) → ℝ) (y : Fin n → ℂ)
    {i j : Fin (n+1)} (hne : i≠j) :
    ‖pathAmplitudeExpansion u t y i j‖^2=∑ e, ‖y e‖^2*‖pathNormalizedAmplitudeEdge u t e i j‖^2 := by
  let T (e : Fin n) := pathNormalizedAmplitudeEdge u t e i j
  have h (e : Fin n) (he : T e≠0) : pathAmplitudeIncident i e ∧ pathAmplitudeIncident j e := by
    constructor
    · by_contra he'
      exact he (pathNormalizedAmplitudeEdge_zero_of_not_incident u t e i j (Or.inl he'))
    · by_contra he'
      exact he (pathNormalizedAmplitudeEdge_zero_of_not_incident u t e i j (Or.inr he'))
  rw [pathAmplitudeExpansion_apply]
  change ‖∑ e, y e*T e‖^2=∑ e, ‖y e‖^2*‖T e‖^2
  by_cases h₀ : ∃ e, T e≠0
  · obtain ⟨e,he⟩ := h₀
    have hOnly (f : Fin n) (hf : f≠e) : T f=0 := by
      by_contra hf'
      exact hf (pathAmplitudeIncident_edge_unique_of_offDiagonal hne (h f hf').1 (h f hf').2 (h e he).1 (h e he).2)
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _) (fun f _ hf ↦ by rw [hOnly f hf,mul_zero]),
      Finset.sum_eq_single_of_mem e (Finset.mem_univ _)
        (fun f _ hf ↦ by rw [hOnly f hf,norm_zero,zero_pow (by decide : 2≠0),mul_zero]),
      norm_mul,mul_pow]
  · have hZero (e : Fin n) : T e=0 := by
      by_contra he
      exact h₀ ⟨e,he⟩
    simp [hZero]

theorem sq_norm_pathAmplitudeExpansion_diag_le (u t : Fin (n+1) → ℝ) (y : Fin n → ℂ)
    (i : Fin (n+1)) :
    ‖pathAmplitudeExpansion u t y i i‖^2≤2*∑ e, ‖y e‖^2*‖pathNormalizedAmplitudeEdge u t e i i‖^2 := by
  let S := Finset.univ.filter (pathAmplitudeIncident i)
  let T (e : Fin n) := y e*pathNormalizedAmplitudeEdge u t e i i
  have hSum : (∑ e, T e)=∑ e∈S, T e := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e _ he
    have he' : ¬pathAmplitudeIncident i e := fun h ↦ he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [T,pathNormalizedAmplitudeEdge_zero_of_not_incident u t e i i (Or.inl he')]
  rw [pathAmplitudeExpansion_apply]
  change ‖∑ e, T e‖^2≤_
  rw [hSum]
  calc
    _ ≤ (∑ e∈S, ‖T e‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (S.card:ℝ)*(∑ e∈S, ‖T e‖^2) := sq_sum_le_card_mul_sum_sq
    _ ≤ 2*(∑ e∈S, ‖T e‖^2) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_pathAmplitudeIncident_le_two i)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [T,norm_mul,mul_pow] using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (pathAmplitudeIncident i) Finset.univ) (fun e _ _ ↦ sq_nonneg ‖T e‖)

end NHBandPoisson
