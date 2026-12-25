module

public import NHBandPoisson.JointPathAmplitudeSupport

/-! The normalized amplitude map has width-independent two-sided bounds
using only the right profile's neighboring ratios. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

private theorem pathNormalizedAmplitudeEdge_offDiagonal_support (u t : Fin (n+1) → ℝ)
    (e : Fin n) (i j : Fin (n+1)) (hne : i≠j)
    (h : ¬(i=e.castSucc ∧ j=e.succ) ∧ ¬(i=e.succ ∧ j=e.castSucc)) :
    pathNormalizedAmplitudeEdge u t e i j=0 := by
  by_contra h₀
  have hi : pathAmplitudeIncident i e := by
    by_contra hn
    exact h₀ (pathNormalizedAmplitudeEdge_zero_of_not_incident u t e i j (Or.inl hn))
  have hj : pathAmplitudeIncident j e := by
    by_contra hn
    exact h₀ (pathNormalizedAmplitudeEdge_zero_of_not_incident u t e i j (Or.inr hn))
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hne (hi.trans hj.symm)
  · exact h.1 ⟨hi,hj⟩
  · exact h.2 ⟨hi,hj⟩
  · exact hne (hi.trans hj.symm)

theorem sum_sq_norm_pathNormalizedAmplitudeEdge_offDiag (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (e : Fin n) :
    (∑ i, ∑ j, if i≠j then ‖pathNormalizedAmplitudeEdge u t e i j‖^2 else 0)=1 := by
  let T := pathNormalizedAmplitudeEdge u t e
  have hne : e.succ≠e.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ,Fin.val_castSucc] at hv
    omega
  have h (i j : Fin (n+1)) :
      (if i≠j then ‖T i j‖^2 else 0)=
        (if i=e.castSucc then if j=e.succ then ‖T e.castSucc e.succ‖^2 else 0 else 0)+
        (if i=e.succ then if j=e.castSucc then ‖T e.succ e.castSucc‖^2 else 0 else 0) := by
    by_cases h₁ : i=e.castSucc ∧ j=e.succ
    · obtain ⟨rfl,rfl⟩ := h₁
      simp [hne,hne.symm]
    by_cases h₂ : i=e.succ ∧ j=e.castSucc
    · obtain ⟨rfl,rfl⟩ := h₂
      simp [hne,hne.symm]
    have hZero : (if i≠j then ‖T i j‖^2 else 0)=0 := by
      split
      · rw [show T i j=0 from pathNormalizedAmplitudeEdge_offDiagonal_support u t e i j ‹_› ⟨h₁,h₂⟩,
          norm_zero,zero_pow (by decide : 2≠0)]
      · rfl
    rw [hZero]
    by_cases hi₁ : i=e.castSucc
    · have hi₂ : i≠e.succ := fun hx ↦ hne (hx.symm.trans hi₁)
      have hj : j≠e.succ := fun hx ↦ h₁ ⟨hi₁,hx⟩
      simp only [ite_eq_left hi₁,ite_eq_right hi₂,ite_eq_right hj,zero_add]
    · rw [ite_eq_right hi₁]
      by_cases hi₂ : i=e.succ
      · rw [ite_eq_left hi₂,ite_eq_right (fun hx ↦ h₂ ⟨hi₂,hx⟩),zero_add]
      · rw [ite_eq_right hi₂,zero_add]
  change (∑ i, ∑ j, if i≠j then ‖T i j‖^2 else 0)=1
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_ite_eq',
    Finset.sum_const_zero,Finset.mem_univ,ite_true]
  exact sq_norm_pathNormalizedAmplitudeEdge_offDiagonal_sum u t hu ht e

theorem sum_sq_norm_pathAmplitudeExpansion_offDiag (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (y : Fin n → ℂ) :
    (∑ i, ∑ j, if i≠j then ‖pathAmplitudeExpansion u t y i j‖^2 else 0)=∑ e, ‖y e‖^2 := by
  have h (i j : Fin (n+1)) :
      (if i≠j then ‖pathAmplitudeExpansion u t y i j‖^2 else 0)=
        ∑ e, ‖y e‖^2*(if i≠j then ‖pathNormalizedAmplitudeEdge u t e i j‖^2 else 0) := by
    by_cases hne : i≠j
    · simp only [ite_eq_left hne]
      exact sq_norm_pathAmplitudeExpansion_offDiag u t y hne
    · simp [hne]
  simp only [h]
  let H (i j : Fin (n+1)) (e : Fin n) :=
    ‖y e‖^2*(if i≠j then ‖pathNormalizedAmplitudeEdge u t e i j‖^2 else 0)
  change (∑ i, ∑ j, ∑ e, H i j e)=_
  calc
    _ = ∑ i, ∑ e, ∑ j, H i j e :=
      Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = ∑ e, ∑ i, ∑ j, H i j e := Finset.sum_comm
    _ = _ := by
      simp only [H,← Finset.mul_sum,sum_sq_norm_pathNormalizedAmplitudeEdge_offDiag u t hu ht,mul_one]

theorem sum_sq_norm_pathNormalizedAmplitudeEdge_diag_le (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (e : Fin n) :
    (∑ i, ‖pathNormalizedAmplitudeEdge u t e i i‖^2)≤t e.succ/t e.castSucc+t e.castSucc/t e.succ := by
  let T := pathNormalizedAmplitudeEdge u t e
  have hne : e.succ≠e.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ,Fin.val_castSucc] at hv
    omega
  have h (i : Fin (n+1)) : ‖T i i‖^2=
      (if i=e.castSucc then ‖T e.castSucc e.castSucc‖^2 else 0)+
        (if i=e.succ then ‖T e.succ e.succ‖^2 else 0) := by
    by_cases h₁ : i=e.castSucc
    · subst i
      simp [hne.symm]
    by_cases h₂ : i=e.succ
    · subst i
      simp [hne]
    have hz : T i i=0 := pathNormalizedAmplitudeEdge_zero_of_not_incident u t e i i (Or.inl (not_or.mpr ⟨h₁,h₂⟩))
    simp [h₁,h₂,hz]
  change (∑ i, ‖T i i‖^2)≤_
  rw [Finset.sum_congr rfl (fun i _ ↦ h i)]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact add_le_add (sq_norm_pathNormalizedAmplitudeEdge_diagonal_le u t hu ht e).1
    (sq_norm_pathNormalizedAmplitudeEdge_diagonal_le u t hu ht e).2

theorem pathAmplitudeExpansion_sq_frobenius_bounds (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) {C : ℝ}
    (hRight : ∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C) (y : Fin n → ℂ) :
    let S := ∑ i, ∑ j, ‖pathAmplitudeExpansion u t y i j‖^2
    (∑ e, ‖y e‖^2)≤S ∧ S≤(1+4*C)*(∑ e, ‖y e‖^2) := by
  let A := pathAmplitudeExpansion u t y
  let T := pathNormalizedAmplitudeEdge u t
  have hSplit : (∑ i, ∑ j, ‖A i j‖^2)=
      (∑ i, ‖A i i‖^2)+(∑ i, ∑ j, if i≠j then ‖A i j‖^2 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hEntry : (∑ j, if j=i then ‖A i j‖^2 else 0)=‖A i i‖^2 := by simp
    rw [← hEntry]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i=j
    · subst j
      simp
    · have hj : j≠i := fun he ↦ h he.symm
      simp [h,hj]
  have hDiag : (∑ i, ‖A i i‖^2)≤4*C*(∑ e, ‖y e‖^2) := by
    calc
      _ ≤ ∑ i, 2*∑ e, ‖y e‖^2*‖T e i i‖^2 :=
        Finset.sum_le_sum (fun i _ ↦ sq_norm_pathAmplitudeExpansion_diag_le u t y i)
      _ = 2*∑ e, ‖y e‖^2*(∑ i, ‖T e i i‖^2) := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ _ := by
        rw [show 4*C=2*(2*C) by ring, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro e _
        rw [mul_comm (2*C)]
        exact mul_le_mul_of_nonneg_left
          ((sum_sq_norm_pathNormalizedAmplitudeEdge_diag_le u t hu ht e).trans
            (by linarith [(hRight e).1,(hRight e).2])) (sq_nonneg _)
  change (∑ e, ‖y e‖^2)≤(∑ i, ∑ j, ‖A i j‖^2) ∧ _
  rw [hSplit,sum_sq_norm_pathAmplitudeExpansion_offDiag u t hu ht y]
  exact ⟨le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),by linarith only [hDiag]⟩

end NHBandPoisson
