module

public import NHBandPoisson.CrossoverFreeCholeskyConeReadout

/-! Common changes of the log diagonals act by scalar multiplication
of the Cholesky path. They leave the row shear weights and the marked
cone conjugation unchanged. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "B" => C(unitInterval,ℝ)

def crossoverCholeskyPathScale {k : ℕ} (s : B) (x : X[k]) : X[k] :=
  (⟨fun t i ↦ s t+x.1 t i,continuous_pi fun i ↦ s.continuous.add
    ((continuous_apply i).comp x.1.continuous)⟩,
   ⟨fun t ↦ (Real.exp (s t):ℂ) • x.2 t,
     (Complex.continuous_ofReal.comp (Real.continuous_exp.comp s.continuous)).smul x.2.continuous⟩)

theorem crossoverPositiveShearPathWeight_commonScale {k : ℕ} (s : B) (x : X[k]) (t : unitInterval) :
    crossoverPositiveShearPathWeight k (crossoverCholeskyPathScale s x,t)=
      (Real.exp (s t):ℂ) • crossoverPositiveShearPathWeight k (x,t) := by
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,crossoverPositiveShearPathWeight]
  by_cases hij : i < j
  · simp [hij]
  by_cases he : i=j
  · subst j
    simp only [lt_irrefl,ite_false,ite_true,crossoverCholeskyPathScale,ContinuousMap.coe_mk,
      Real.exp_add,Complex.ofReal_mul]
  · simp only [hij,he,ite_false,crossoverCholeskyPathScale,ContinuousMap.coe_mk,Pi.smul_apply,smul_eq_mul]

private theorem crossoverInv_smul_of_ne_zero {k : ℕ} (c : ℂ) (hc : c≠0)
    (A : M[k]) (hA : IsUnit A.det) :
    (c • A)⁻¹=c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_nonsing_inv _ hA,mul_inv_cancel₀ hc,one_smul]

theorem crossoverTriangularShearWeight_commonScale {k : ℕ} (s v : B) (x : X[k]) (t : unitInterval) :
    crossoverTriangularShearWeight k ((crossoverCholeskyPathScale s x,s+v),t)=
      crossoverTriangularShearWeight k ((x,v),t) := by
  unfold crossoverTriangularShearWeight
  dsimp only
  rw [crossoverPositiveShearPathWeight_commonScale,
    crossoverInv_smul_of_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) _
      (isUnit_det_crossoverPositiveShearPathWeight k (x,t)),smul_smul]
  change (((Real.exp (s t+v t):ℝ):ℂ)*(Real.exp (s t):ℂ)⁻¹) • _=_
  rw [Real.exp_add,Complex.ofReal_mul,mul_comm (a:=(Real.exp (s t):ℂ)),mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),mul_one]

theorem crossoverTriangularShearWeightPath_commonScale {k : ℕ} (s v : B) (x : X[k]) :
    crossoverTriangularShearWeightPath k (crossoverCholeskyPathScale s x,s+v)=
      crossoverTriangularShearWeightPath k (x,v) := by
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    funext i
    change (s t+v t)-(s t+x.1 t i)=v t-x.1 t i
    ring
  · exact ContinuousMap.ext fun t ↦ crossoverTriangularShearWeight_commonScale s v x t

theorem crossoverTriangularRowMatrix_commonScale {k : ℕ} (a b : ℝ) (A : M[k]) (z : Fin k→ℂ) :
    crossoverTriangularRowMatrix k ((Real.exp b:ℂ) • A,b+a,z)=
      (Real.exp b:ℂ) • crossoverTriangularRowMatrix k (A,a,z) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · simp [crossoverTriangularRowMatrix,Matrix.smul_apply]
  · change (z ᵥ* ((Real.exp b:ℂ) • A)) j=(Real.exp b:ℂ)*(z ᵥ* A) j
    rw [Matrix.vecMul_smul,Pi.smul_apply,smul_eq_mul]
  · simp only [crossoverTriangularRowMatrix,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,
      Real.exp_add,Complex.ofReal_mul,mul_assoc]

theorem crossoverQuadraticStateExtend_commonScale {k : ℕ} (s v : B) (x : X[k])
    (z : C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))) :
    crossoverQuadraticStateExtend k ((crossoverCholeskyPathScale s x,s+v),z)=
      crossoverCholeskyPathScale s (crossoverQuadraticStateExtend k ((x,v),z)) := by
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    funext i
    induction i using Fin.lastCases with
    | last => simp [crossoverQuadraticStateExtend,crossoverCholeskyPathScale,crossoverAppendLogPath]
    | cast j => simp [crossoverQuadraticStateExtend,crossoverCholeskyPathScale,crossoverAppendLogPath]
  · apply ContinuousMap.ext
    intro t
    let e : (Fin k⊕Fin 1)≃Fin (k+1) := finSumFinEquiv
    let z' := crossoverConjugateShearPath z t
    change (crossoverTriangularRowMatrix k ((Real.exp (s t):ℂ) • x.2 t,s t+v t,z')).submatrix e.symm e.symm=
      (Real.exp (s t):ℂ) • (crossoverTriangularRowMatrix k (x.2 t,v t,z')).submatrix e.symm e.symm
    exact congrArg (fun A : Matrix (Fin k⊕Fin 1) (Fin k⊕Fin 1) ℂ ↦ A.submatrix e.symm e.symm)
      (crossoverTriangularRowMatrix_commonScale (v t) (s t) (x.2 t) z')

theorem crossoverCholeskyConeReadout_commonScale {k : ℕ} (s : B) (x : X[k]) (t : unitInterval) :
    crossoverCholeskyConeReadout k (crossoverCholeskyPathScale s x) t=
      (Real.exp (2*s t):ℂ) • crossoverCholeskyConeReadout k x t := by
  let J := crossoverPositiveShearPathWeight k (x,t)
  change crossoverPositiveShearPathWeight k (crossoverCholeskyPathScale s x,t)*
    (crossoverPositiveShearPathWeight k (crossoverCholeskyPathScale s x,t))ᴴ=
    (Real.exp (2*s t):ℂ) • (J*Jᴴ)
  rw [crossoverPositiveShearPathWeight_commonScale,Matrix.conjTranspose_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Complex.ofReal_mul,← Real.exp_add,two_mul,J]

theorem crossoverCholeskyConeReadout_commonScale_conjugation {k : ℕ}
    (s : B) (x : X[k]) (t : unitInterval) (A : M[k]) :
    let F := crossoverCholeskyConeReadout k x t
    let G := crossoverCholeskyConeReadout k (crossoverCholeskyPathScale s x) t
    G*A*G⁻¹=F*A*F⁻¹ := by
  intro F G
  have hF : IsUnit F.det := by
    change IsUnit (crossoverCholeskyConeReadout k x t).det
    rw [det_crossoverCholeskyConeReadout,isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hG : G=(Real.exp (2*s t):ℂ) • F := crossoverCholeskyConeReadout_commonScale s x t
  rw [hG,crossoverInv_smul_of_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) _ hF,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),one_smul]

end NHBandPoisson
