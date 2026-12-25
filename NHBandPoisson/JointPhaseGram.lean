module

public import NHBandPoisson.JointPhaseLinearExpansion
public import NHBandPoisson.OpenSpatialDecay

/-! The physical phase quadratic form is a Hermitian Gram form with
bandwidth two in the interleaved coordinate order. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhaseGramColumns (u t : Fin (n+1) → ℝ) (z : ℂ) :
    Matrix (Fin (n+1) × Fin (n+1)) (Fin (2*n+1)) ℂ :=
  Matrix.of fun p j ↦ pathPhaseBasisMatrix u t z j p.1 p.2

noncomputable def pathPhaseIndexedPenalty (t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ) (i : Fin (2*n+1)) : ℝ :=
  ((pathPhaseIndexEquiv n).symm i).elim (pathPhaseVertexPenalty t κ z) (fun _ ↦ 0)

@[simp] theorem pathPhaseIndexedPenalty_vertex (t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ) (j : Fin (n+1)) :
    pathPhaseIndexedPenalty t κ z (pathPhaseVertexIndex j)=pathPhaseVertexPenalty t κ z j := by
  simp [pathPhaseIndexedPenalty]

@[simp] theorem pathPhaseIndexedPenalty_edge (t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ) (e : Fin n) :
    pathPhaseIndexedPenalty t κ z (pathPhaseEdgeIndex e)=0 := by
  simp [pathPhaseIndexedPenalty]

noncomputable def pathPhaseGram (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ) :
    Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ :=
  ((3:ℝ):ℂ) • ((pathPhaseGramColumns u t z)ᴴ*pathPhaseGramColumns u t z)+
    Matrix.diagonal (fun i ↦ (pathPhaseIndexedPenalty t κ z i:ℂ))

theorem isHermitian_pathPhaseGram (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ) :
    (pathPhaseGram u t κ z).IsHermitian := by
  unfold Matrix.IsHermitian pathPhaseGram
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.diagonal_conjTranspose]
  have hStar : (star fun i ↦ (pathPhaseIndexedPenalty t κ z i:ℂ))=
      (fun i ↦ (pathPhaseIndexedPenalty t κ z i:ℂ)) := by
    funext i
    exact Complex.conj_ofReal _
  rw [hStar]
  simp only [Complex.star_def,Complex.conj_ofReal]

private theorem phaseQuadraticEnergy_add {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (g : I → ℂ) :
    phaseQuadraticEnergy (A+B) g=phaseQuadraticEnergy A g+phaseQuadraticEnergy B g := by
  simp only [phaseQuadraticEnergy,Matrix.add_mulVec,dotProduct_add,Complex.add_re]

private theorem phaseQuadraticEnergy_smul {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (r : ℝ) (g : I → ℂ) :
    phaseQuadraticEnergy ((r:ℂ) • A) g=r*phaseQuadraticEnergy A g := by
  simp only [phaseQuadraticEnergy,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul]

private theorem phaseQuadraticEnergy_gram {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (B : Matrix J I ℂ) (g : I → ℂ) :
    phaseQuadraticEnergy (Bᴴ*B) g=∑ j, ‖(B*ᵥg) j‖^2 := by
  unfold phaseQuadraticEnergy
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum,
    mul_comm (conj _) _,Complex.mul_conj,Complex.ofReal_re,← Complex.sq_norm]

private theorem phaseQuadraticEnergy_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (g : I → ℂ) :
    phaseQuadraticEnergy (Matrix.diagonal fun i ↦ (d i:ℂ)) g=∑ i, d i*‖g i‖^2 := by
  unfold phaseQuadraticEnergy dotProduct
  simp only [Matrix.mulVec_diagonal,Complex.re_sum,Pi.star_apply,Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [show conj (g i)*((d i:ℂ)*g i)=(d i:ℂ)*(g i*conj (g i)) by ring,
    Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re,← Complex.sq_norm]

theorem phaseQuadraticEnergy_pathPhaseGram (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ)
    (g : Fin (2*n+1) → ℂ) :
    phaseQuadraticEnergy (pathPhaseGram u t κ z) g=
      pathPhaseQuadraticPotential u t κ z (fun i ↦ g (pathPhaseEdgeIndex i)) (fun i ↦ g (pathPhaseVertexIndex i)) := by
  let B := pathPhaseGramColumns u t z
  let C := pathAmplitudeExpansion u t (fun i ↦ g (pathPhaseEdgeIndex i))+
    z • pathAngleProjectedMatrix u (fun i ↦ g (pathPhaseVertexIndex i))
  have hB (p : Fin (n+1) × Fin (n+1)) : (B*ᵥg) p=C p.1 p.2 := by
    have h := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ A p.1 p.2)
      (sum_pathPhaseBasisMatrix u t z g)
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
    change (∑ j, pathPhaseBasisMatrix u t z j p.1 p.2*g j)=_
    simpa only [mul_comm] using h
  have hC : (∑ p, ‖(B*ᵥg) p‖^2)=‖C‖^2 := by
    rw [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass,Fintype.sum_prod_type]
    simp only [hB]
    rw [Finset.sum_comm]
  have hDiag := sum_pathPhaseCoordinates (n := n)
    (fun j ↦ pathPhaseIndexedPenalty t κ z j*‖g j‖^2)
  simp only [pathPhaseIndexedPenalty_vertex,pathPhaseIndexedPenalty_edge,zero_mul,
    Finset.sum_const_zero,add_zero] at hDiag
  change phaseQuadraticEnergy (((3:ℝ):ℂ) • (Bᴴ*B)+
    Matrix.diagonal (fun i ↦ (pathPhaseIndexedPenalty t κ z i:ℂ))) g=_
  rw [phaseQuadraticEnergy_add,phaseQuadraticEnergy_smul,
    phaseQuadraticEnergy_gram,phaseQuadraticEnergy_diagonal,hC,hDiag]
  rfl

theorem pathPhaseGram_band (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ)
    (i j : Fin (2*n+1)) (h : pathPhaseGram u t κ z i j≠0) :
    openBlockDistance i j≤2 := by
  by_contra hfar
  have hij : i≠j := by
    intro hi
    subst j
    exact hfar (by simp [openBlockDistance])
  apply h
  unfold pathPhaseGram pathPhaseGramColumns
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ hij,add_zero,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro p _
  by_cases hi : pathPhaseBasisMatrix u t z i p.1 p.2=0
  · simp [hi]
  by_cases hj : pathPhaseBasisMatrix u t z j p.1 p.2=0
  · simp [hj]
  have hI := pathPhaseBasisMatrix_col_local u t z i p.1 p.2 hi
  have hJ := pathPhaseBasisMatrix_col_local u t z j p.1 p.2 hj
  exfalso
  apply hfar
  unfold openBlockDistance
  omega

end NHBandPoisson
