module

public import NHBandPoisson.JointPhaseGram

/-! Coercivity and absolute row bounds for the phase Gram form on a
regular right mass profile. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {n : ℕ}

theorem pathPhaseGram_coercive (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i)
    {C K₀ K₁ κ : ℝ} (hK₀ : 0≤K₀)
    (hRight : ∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C)
    {z : ℂ} (hz : ‖z‖≤1)
    (hPenalty : ∀ j, K₀≤pathPhaseVertexPenalty t κ z j ∧ pathPhaseVertexPenalty t κ z j≤K₁)
    (g : Fin (2*n+1) → ℂ) :
    min (3/2) (K₀/3)*(∑ i, ‖g i‖^2)≤phaseQuadraticEnergy (pathPhaseGram u t κ z) g := by
  rw [phaseQuadraticEnergy_pathPhaseGram,sum_pathPhaseCoordinates (n := n)]
  conv_lhs => arg 2; rw [add_comm]
  exact (pathPhaseQuadraticPotential_coercive u t hu ht hK₀ hRight hz hPenalty _ _).1

private theorem normSq_pathPhaseBasisMatrix_le (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) {C : ℝ} (hC : 0≤C)
    (hRight : ∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C)
    {z : ℂ} (hz : ‖z‖≤1) (j : Fin (2*n+1)) :
    ‖pathPhaseBasisMatrix u t z j‖^2≤1+4*C := by
  obtain ⟨i,rfl⟩ := (pathPhaseIndexEquiv n).surjective j
  rcases i with i | e
  · rw [pathPhaseIndexEquiv_vertex,pathPhaseBasisMatrix_vertex]
    have hP := norm_pathAngleProjectedMatrix_le u hu (Pi.single i 1)
    have hi : (∑ j, ‖(Pi.single i (1:ℂ) : Fin (n+1) → ℂ) j‖^2)=1 := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])]
      simp
    rw [hi,Real.sqrt_one] at hP
    have h := (mul_le_mul_of_nonneg_left hP (norm_nonneg z)).trans (by simpa using hz)
    rw [← norm_smul] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith)
  · rw [pathPhaseIndexEquiv_edge,pathPhaseBasisMatrix_edge]
    let y : Fin n → ℂ := Pi.single e 1
    have hY : pathAmplitudeExpansion u t y=pathNormalizedAmplitudeEdge u t e := by
      unfold pathAmplitudeExpansion
      rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)
        (fun j _ hj ↦ by simp [y,Pi.single_eq_of_ne hj])]
      simp [y]
    have hY₀ : (∑ j, ‖y j‖^2)=1 := by
      rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)
        (fun j _ hj ↦ by simp [y,Pi.single_eq_of_ne hj])]
      simp [y]
    have h := (pathAmplitudeExpansion_sq_frobenius_bounds u t hu ht hRight y).2
    change (∑ i, ∑ j, ‖pathAmplitudeExpansion u t y i j‖^2)≤(1+4*C)*(∑ j, ‖y j‖^2) at h
    rw [hY,hY₀,mul_one,Finset.sum_comm] at h
    rw [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass]
    exact h

theorem norm_pathPhaseGram_entry_le (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) {C K κ : ℝ} (hC : 0≤C) (hK : 0≤K)
    (hRight : ∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C)
    {z : ℂ} (hz : ‖z‖≤1) (hPenalty : ∀ j, 0≤pathPhaseVertexPenalty t κ z j ∧ pathPhaseVertexPenalty t κ z j≤K)
    (i j : Fin (2*n+1)) :
    ‖pathPhaseGram u t κ z i j‖≤3*(1+4*C)+K := by
  let B := pathPhaseGramColumns u t z
  let P := pathPhaseBasisMatrix u t z
  have hP (i : Fin (2*n+1)) : (∑ p : Fin (n+1) × Fin (n+1), ‖B p i‖^2)≤1+4*C := by
    rw [Fintype.sum_prod_type]
    change (∑ p, ∑ q, ‖P i p q‖^2)≤_
    rw [Finset.sum_comm]
    change matrixSquareMass (P i)≤_
    rw [← frobenius_norm_sq_eq_matrixSquareMass]
    exact normSq_pathPhaseBasisMatrix_le u t hu ht hC hRight hz i
  have hG : ‖(Bᴴ*B) i j‖≤1+4*C := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
    calc
      _ ≤ ∑ p, ‖star (B p i)*B p j‖ := norm_sum_le _ _
      _ ≤ ∑ p, (‖B p i‖^2+‖B p j‖^2)/2 := by
        apply Finset.sum_le_sum
        intro p _
        rw [norm_mul,norm_star]
        nlinarith [sq_nonneg (‖B p i‖-‖B p j‖)]
      _ ≤ _ := by
        have hEq :
            (∑ p, (‖B p i‖^2+‖B p j‖^2)/2)=((∑ p, ‖B p i‖^2)+(∑ p, ‖B p j‖^2))/2 := by
          simp only [div_eq_mul_inv,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
        rw [hEq]
        linarith [hP i,hP j]
  have hD : ‖(Matrix.diagonal (fun k ↦ (pathPhaseIndexedPenalty t κ z k:ℂ))) i j‖≤K := by
    by_cases h : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs]
      obtain ⟨k,rfl⟩ := (pathPhaseIndexEquiv n).surjective i
      rcases k with k | e
      · simp only [pathPhaseIndexEquiv_vertex,pathPhaseIndexedPenalty_vertex,abs_of_nonneg (hPenalty k).1]
        exact (hPenalty k).2
      · simp [hK]
    · simp [Matrix.diagonal_apply_ne _ h,hK]
  unfold pathPhaseGram
  simp only [Matrix.add_apply,Matrix.smul_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ hD)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
  exact mul_le_mul_of_nonneg_left hG (by norm_num)

private theorem card_close_pathPhaseIndices_le_five (i : Fin (2*n+1)) :
    (Finset.univ.filter (fun j : Fin (2*n+1) ↦ openBlockDistance i j≤2)).card≤5 := by
  let S := Finset.univ.filter (fun j : Fin (2*n+1) ↦ openBlockDistance i j≤2)
  have hNear (j : S) : j.val.val ≤ i.val+2 ∧ i.val ≤ j.val.val+2 := by
    have h : openBlockDistance i j.val≤2 := (Finset.mem_filter.mp j.property).2
    unfold openBlockDistance at h
    omega
  let f (j : S) : Fin 5 := ⟨j.val.val+2-i.val,by have := hNear j; omega⟩
  have hf : Function.Injective f := by
    intro j k h
    have h' := congrArg Fin.val h
    change j.val.val+2-i.val=k.val.val+2-i.val at h'
    apply Subtype.ext
    apply Fin.ext
    have hj := (hNear j).2
    have hk := (hNear k).2
    omega
  simpa only [Fintype.card_coe,Fintype.card_fin,S] using Fintype.card_le_of_injective f hf

theorem sum_norm_pathPhaseGram_row_le (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) {C K κ : ℝ} (hC : 0≤C) (hK : 0≤K)
    (hRight : ∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C)
    {z : ℂ} (hz : ‖z‖≤1) (hPenalty : ∀ j, 0≤pathPhaseVertexPenalty t κ z j ∧ pathPhaseVertexPenalty t κ z j≤K)
    (i : Fin (2*n+1)) :
    (∑ j, ‖pathPhaseGram u t κ z i j‖)≤5*(3*(1+4*C)+K) := by
  let S := Finset.univ.filter (fun j : Fin (2*n+1) ↦ openBlockDistance i j≤2)
  have hEq : (∑ j, ‖pathPhaseGram u t κ z i j‖)=∑ j∈S, ‖pathPhaseGram u t κ z i j‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj ↦ ?_)
    have hZero : pathPhaseGram u t κ z i j=0 := by
      by_contra h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pathPhaseGram_band u t κ z i j h⟩)
    rw [hZero,norm_zero]
  rw [hEq]
  calc
    _ ≤ ∑ _∈S, (3*(1+4*C)+K) :=
      Finset.sum_le_sum (fun j _ ↦ norm_pathPhaseGram_entry_le u t hu ht hC hK hRight hz hPenalty i j)
    _ = (S.card:ℝ)*(3*(1+4*C)+K) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_close_pathPhaseIndices_le_five i) (by positivity)

end NHBandPoisson
