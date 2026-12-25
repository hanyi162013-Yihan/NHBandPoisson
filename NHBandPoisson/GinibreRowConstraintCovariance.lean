module

public import NHBandPoisson.GaussianConstraintCovariance

/-! For the weighted closing constraint, the covariance is the
cyclic covariance contracted against the row-weight matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Kronecker

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def ginibreRowConstraintMatrix (E : J → Matrix I I ℂ) : Matrix I (J × I) ℂ :=
  fun a p ↦ conj (E p.1 p.2 a)

omit [DecidableEq I] in
theorem ginibreRowConstraintMatrix_mulVec (E : J → Matrix I I ℂ) (x : J × I → ℂ) :
    ginibreRowConstraintMatrix E *ᵥ x =
      ∑ i, (E i)ᴴ *ᵥ (fun b ↦ x (i,b)) := by
  funext a
  simp only [Matrix.mulVec, dotProduct,ginibreRowConstraintMatrix,Finset.sum_apply,
    Matrix.conjTranspose_apply,Complex.star_def,Fintype.sum_prod_type]

omit [Fintype J] [DecidableEq I] in
theorem ginibreRowConstraintMatrix_conjTranspose_mulVec (E : J → Matrix I I ℂ) (x : I → ℂ)
    (i : J) (a : I) :
    ((ginibreRowConstraintMatrix E)ᴴ *ᵥ x) (i,a)=(E i *ᵥ x) a := by
  simp [Matrix.mulVec,dotProduct,ginibreRowConstraintMatrix,Matrix.conjTranspose_apply]

theorem ginibreRowConstraintCovariance_eq_sum (K : Matrix J J ℂ) (E : J → Matrix I I ℂ) :
    gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ)) (ginibreRowConstraintMatrix E) =
      ∑ i, ∑ j, K i j • ((E i)ᴴ*E j) := by
  let A := ginibreRowConstraintMatrix E
  unfold gaussianConstraintCovariance
  ext a b
  change (A*(K ⊗ₖ (1:Matrix I I ℂ))*Aᴴ) a b=_
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.conjTranspose_apply,Complex.star_def]
  have he (i j : J) (u : I) :
      (∑ v : I, (K i j*(1:Matrix I I ℂ) u v)*conj (A b (j,v))) =
        K i j*E j u b := by
    rw [Finset.sum_eq_single u]
    · simp [A,ginibreRowConstraintMatrix]
    · intro v _ hv
      rw [Matrix.one_apply_ne hv.symm,mul_zero,zero_mul]
    · simp
  simp_rw [he]
  simp only [A,ginibreRowConstraintMatrix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem ginibreRowConstraintMatrix_adjoint_injective_of_sum_unit (E : J → Matrix I I ℂ)
    (hE : IsUnit (∑ i, E i)) :
    Function.Injective ((ginibreRowConstraintMatrix E)ᴴ *ᵥ ·) := by
  classical
  intro x y h
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hE)
  funext b
  have he (i : J) : (E i *ᵥ x) b=(E i *ᵥ y) b := by
    simpa only [ginibreRowConstraintMatrix_conjTranspose_mulVec] using
      congrFun h (i,b)
  simp only [Matrix.sum_mulVec,Finset.sum_apply,he]

theorem posDef_ginibreRowConstraintCovariance {S : Matrix (J × I) (J × I) ℂ}
    (hS : S.PosDef) (E : J → Matrix I I ℂ) (hE : IsUnit (∑ i, E i)) :
    (gaussianConstraintCovariance S (ginibreRowConstraintMatrix E)).PosDef := by
  simpa only [Matrix.conjTranspose_conjTranspose,gaussianConstraintCovariance] using
    hS.conjTranspose_mul_mul_same (ginibreRowConstraintMatrix_adjoint_injective_of_sum_unit E hE)

end NHBandPoisson
