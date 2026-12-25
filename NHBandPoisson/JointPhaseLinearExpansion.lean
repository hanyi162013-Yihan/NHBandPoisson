module

public import NHBandPoisson.JointPhasePhysicalPotential
public import NHBandPoisson.JointPhaseIndex

/-! Linear expansion of the shifted amplitude matrix in interleaved
angle and edge coordinates. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {n : ℕ}

theorem pathAngleProjectedMatrix_single_col_zero (u : Fin (n+1) → ℝ) (k i j : Fin (n+1))
    (hne : j≠k) :
    pathAngleProjectedMatrix u (Pi.single k 1) i j=0 := by
  by_cases h : i=j
  · subst i
    simp [pathAngleProjectedMatrix,pathAngleNormalMatrix,pathAngleNormalCoefficient,Pi.single_eq_of_ne hne]
  · simp [pathAngleProjectedMatrix,Matrix.diagonal_apply_ne _ h,pathAngleNormalMatrix,
      pathAngleNormalCoefficient,Pi.single_eq_of_ne hne]

theorem pathAngleProjectedMatrix_eq_sum_single (u : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ) :
    pathAngleProjectedMatrix u w=∑ j, w j • pathAngleProjectedMatrix u (Pi.single j 1) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun k _ hk ↦ by rw [pathAngleProjectedMatrix_single_col_zero _ _ _ _ hk.symm,mul_zero])]
  by_cases h : OpenAdjacent i j
  · by_cases h' : i=j
    · subst i
      simp [pathAngleProjectedMatrix,pathAngleNormalMatrix,pathAngleNormalCoefficient,div_eq_mul_inv,h]
      ring
    · simp [pathAngleProjectedMatrix,Matrix.diagonal_apply_ne _ h',pathAngleNormalMatrix,
        pathAngleNormalCoefficient,div_eq_mul_inv,h]
      ring
  · have h' : i≠j := fun he ↦ h (Or.inl he)
    simp [pathAngleProjectedMatrix_supported _ _ _ _ h]

noncomputable def pathPhaseBasisMatrix (u t : Fin (n+1) → ℝ) (z : ℂ) (j : Fin (2*n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  ((pathPhaseIndexEquiv n).symm j).elim
    (fun k ↦ z • pathAngleProjectedMatrix u (Pi.single k 1))
    (pathNormalizedAmplitudeEdge u t)

@[simp] theorem pathPhaseBasisMatrix_vertex (u t : Fin (n+1) → ℝ) (z : ℂ) (k : Fin (n+1)) :
    pathPhaseBasisMatrix u t z (pathPhaseVertexIndex k)=z • pathAngleProjectedMatrix u (Pi.single k 1) := by
  simp [pathPhaseBasisMatrix]

@[simp] theorem pathPhaseBasisMatrix_edge (u t : Fin (n+1) → ℝ) (z : ℂ) (e : Fin n) :
    pathPhaseBasisMatrix u t z (pathPhaseEdgeIndex e)=pathNormalizedAmplitudeEdge u t e := by
  simp [pathPhaseBasisMatrix]

theorem sum_pathPhaseBasisMatrix (u t : Fin (n+1) → ℝ) (z : ℂ) (g : Fin (2*n+1) → ℂ) :
    (∑ j, g j • pathPhaseBasisMatrix u t z j)=
      pathAmplitudeExpansion u t (fun e ↦ g (pathPhaseEdgeIndex e))+
       z • pathAngleProjectedMatrix u (fun j ↦ g (pathPhaseVertexIndex j)) := by
  rw [sum_pathPhaseCoordinates]
  simp only [pathPhaseBasisMatrix_vertex,pathPhaseBasisMatrix_edge]
  refine (add_comm _ _).trans ?_
  have hAngle : (∑ j, g (pathPhaseVertexIndex j) • (z • pathAngleProjectedMatrix u (Pi.single j 1))) =
      z • pathAngleProjectedMatrix u (fun j ↦ g (pathPhaseVertexIndex j)) := by
    conv_rhs => rw [pathAngleProjectedMatrix_eq_sum_single,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ smul_comm _ _ _)
  exact congrArg ((pathAmplitudeExpansion u t (fun e ↦ g (pathPhaseEdgeIndex e)))+·) hAngle

theorem pathPhaseBasisMatrix_col_local (u t : Fin (n+1) → ℝ) (z : ℂ) (j : Fin (2*n+1))
    (a b : Fin (n+1)) (h : pathPhaseBasisMatrix u t z j a b≠0) :
    j.val≤2*b.val+1 ∧ 2*b.val≤j.val+1 := by
  obtain ⟨k,rfl⟩ := (pathPhaseIndexEquiv n).surjective j
  rcases k with k | k
  · rw [pathPhaseIndexEquiv_vertex,pathPhaseBasisMatrix_vertex,Matrix.smul_apply] at h
    have hb : b=k := by
      by_contra hne
      exact h (by rw [pathAngleProjectedMatrix_single_col_zero _ _ _ _ hne,smul_zero])
    subst b
    dsimp [pathPhaseVertexIndex]
    omega
  · rw [pathPhaseIndexEquiv_edge,pathPhaseBasisMatrix_edge] at h
    have hb : pathAmplitudeIncident b k := by
      by_contra hb
      exact h (pathNormalizedAmplitudeEdge_zero_of_not_incident u t k a b (Or.inr hb))
    rcases hb with h₁ | h₂
    · rw [h₁]
      simp [pathPhaseIndexEquiv_edge,pathPhaseEdgeIndex] <;> omega
    · rw [h₂]
      simp only [pathPhaseIndexEquiv_edge,pathPhaseEdgeIndex,Fin.val_succ]
      omega

end NHBandPoisson
