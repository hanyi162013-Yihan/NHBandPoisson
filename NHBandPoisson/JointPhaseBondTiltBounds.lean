module

public import NHBandPoisson.JointPhaseBondTilts

/-! Each bond tilt is bounded by the three local squares appearing in
the overlap estimate. -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

def pathPhaseFollowingIndex (j : Fin (n+1)) : Fin (2*n+1) :=
  Fin.lastCases (pathPhaseVertexIndex (Fin.last n)) pathPhaseEdgeIndex j

def pathPhasePrecedingIndex (j : Fin (n+1)) : Fin (2*n+1) :=
  Fin.cases (pathPhaseVertexIndex 0) pathPhaseEdgeIndex j

def pathPhaseLocalIndices (j : Fin (n+1)) : Fin 3 → Fin (2*n+1) :=
  ![pathPhaseVertexIndex j,pathPhasePrecedingIndex j,pathPhaseFollowingIndex j]

theorem pathPhaseCoordinateVertex_cases (i : Fin (2*n+1)) (j : Fin (n+1))
    (h : pathPhaseCoordinateVertex i=j) : i=pathPhaseVertexIndex j ∨ i=pathPhaseFollowingIndex j := by
  obtain ⟨k,rfl⟩ := (pathPhaseIndexEquiv n).surjective i
  rcases k with k | e
  · simp only [pathPhaseIndexEquiv_vertex,pathPhaseCoordinateVertex_vertex] at h
    subst k
    exact Or.inl rfl
  · simp only [pathPhaseIndexEquiv_edge,pathPhaseCoordinateVertex_edge] at h
    subst j
    exact Or.inr (by simp [pathPhaseFollowingIndex])

theorem pathPhaseGram_distinctVertices_zero (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ)
    (j k : Fin (n+1)) (hjk : j≠k) :
    pathPhaseGram u t κ z (pathPhaseVertexIndex j) (pathPhaseVertexIndex k)=0 := by
  have hI : pathPhaseVertexIndex j≠pathPhaseVertexIndex k :=
    fun he ↦ hjk (by simpa only [pathPhaseCoordinateVertex_vertex] using congrArg pathPhaseCoordinateVertex he)
  simp only [pathPhaseGram,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ hI,add_zero]
  apply smul_eq_zero_of_right
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,pathPhaseGramColumns,Matrix.of_apply,
    pathPhaseBasisMatrix_vertex,Matrix.smul_apply]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p.2=j
  · have hk : p.2≠k := fun he ↦ hjk (hp.symm.trans he)
    rw [pathAngleProjectedMatrix_single_col_zero _ _ _ _ hk,smul_zero,mul_zero]
  · rw [pathAngleProjectedMatrix_single_col_zero _ _ _ _ hp,smul_zero,star_zero,zero_mul]

theorem pathPhaseGram_vertex_across_bond_zero (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ)
    (e : Fin n) (i : Fin (2*n+1)) (h : pathPhaseCoordinateVertex i=e.succ) :
    pathPhaseGram u t κ z (pathPhaseVertexIndex e.castSucc) i=0 := by
  have hN : e.castSucc≠e.succ := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_succ,Fin.val_castSucc] at hv
    omega
  rcases pathPhaseCoordinateVertex_cases i _ h with rfl | hi
  · exact pathPhaseGram_distinctVertices_zero u t κ z _ _ hN
  · obtain ⟨j,rfl⟩ := (pathPhaseIndexEquiv n).surjective i
    rcases j with j | f
    · simp only [pathPhaseIndexEquiv_vertex,pathPhaseCoordinateVertex_vertex] at h
      subst j
      exact pathPhaseGram_distinctVertices_zero u t κ z _ _ hN
    · simp only [pathPhaseIndexEquiv_edge,pathPhaseCoordinateVertex_edge] at h
      by_contra hA
      have hb := pathPhaseGram_band u t κ z _ _ hA
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ,Fin.val_castSucc] at hv
      simp only [pathPhaseIndexEquiv_edge,openBlockDistance,pathPhaseVertexIndex,pathPhaseEdgeIndex,
        Fin.val_castSucc] at hb
      omega

theorem pathPhaseGroupedQuadratic_forward (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ) (g : Fin (2*n+1) → ℂ)
    (e : Fin n) :
    pathPhaseGroupedQuadratic (pathPhaseGram u t κ z) g e.castSucc e.succ=
      ∑ j, if pathPhaseCoordinateVertex j=e.succ then
        conj (g (pathPhaseEdgeIndex e))*pathPhaseGram u t κ z (pathPhaseEdgeIndex e) j*g j else 0 := by
  rw [pathPhaseGroupedQuadratic_apply,Finset.sum_eq_single (pathPhaseEdgeIndex e)]
  · simp only [pathPhaseCoordinateVertex_edge,eq_self, true_and]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : pathPhaseCoordinateVertex i=e.castSucc ∧ pathPhaseCoordinateVertex j=e.succ
    · rcases pathPhaseCoordinateVertex_cases i _ h.1 with he | he
      · rw [ite_eq_left h,he,pathPhaseGram_vertex_across_bond_zero u t κ z e j h.2,mul_zero,zero_mul]
      · exact False.elim (hi (by simpa [pathPhaseFollowingIndex] using he))
    · rw [ite_eq_right h]
  · simp

theorem norm_pathPhaseBondTilt_le (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ) {W M : ℝ} (hW : 0≤W)
    (hM : ∀ i, (∑ j, ‖pathPhaseGram u t κ z i j‖)≤M) (g : Fin (2*n+1) → ℂ) (e : Fin n) :
    ‖pathPhaseBondTilt (pathPhaseGram u t κ z) W g e‖≤M*W*(∑ l, ‖g (pathPhaseLocalIndices e.succ l)‖^2) := by
  let i := pathPhaseEdgeIndex e
  let D := ∑ l, ‖g (pathPhaseLocalIndices e.succ l)‖^2
  let A := pathPhaseGram u t κ z
  have hD : D=‖g (pathPhaseVertexIndex e.succ)‖^2+‖g i‖^2+‖g (pathPhaseFollowingIndex e.succ)‖^2 := by
    simp [D,Fin.sum_univ_three,pathPhaseLocalIndices,pathPhasePrecedingIndex,i,add_assoc]
  have hD₀ : 0≤D := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hPoint (j : Fin (2*n+1)) :
      ‖(if pathPhaseCoordinateVertex j=e.succ then conj (g i)*A i j*g j else 0)‖≤‖A i j‖*(D/2) := by
    by_cases h : pathPhaseCoordinateVertex j=e.succ
    · rw [ite_eq_left h,norm_mul,norm_mul,Complex.norm_conj]
      rw [show ‖g i‖*‖A i j‖*‖g j‖=‖A i j‖*(‖g i‖*‖g j‖) by ring]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hAM : ‖g i‖*‖g j‖≤(‖g i‖^2+‖g j‖^2)/2 := by
        nlinarith [sq_nonneg (‖g i‖-‖g j‖)]
      apply hAM.trans
      rw [hD]
      rcases pathPhaseCoordinateVertex_cases j _ h with rfl | rfl <;> nlinarith [sq_nonneg ‖g (pathPhaseVertexIndex e.succ)‖,
        sq_nonneg ‖g (pathPhaseFollowingIndex e.succ)‖]
    · simp only [h,ite_false,norm_zero]
      exact mul_nonneg (norm_nonneg _) (by positivity)
  have hCoeff : ‖pathPhaseGroupedQuadratic A g e.castSucc e.succ‖≤M*(D/2) := by
    rw [show pathPhaseGroupedQuadratic A g e.castSucc e.succ=_ from pathPhaseGroupedQuadratic_forward u t κ z g e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ ↦ hPoint j)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hM i) (by positivity)
  have hW' : -2*W≤0 := by linarith
  change ‖pathPhaseBondTilt A W g e‖≤M*W*D
  rw [pathPhaseBondTilt,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hW']
  exact (mul_le_mul_of_nonneg_left hCoeff (by linarith)).trans_eq (by ring)

end NHBandPoisson
