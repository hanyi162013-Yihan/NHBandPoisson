module

public import NHBandPoisson.CrossoverSchurPinFlatEntire
public import NHBandPoisson.CrossoverSchurPinSpectralFloor

/-! A central off-diagonal determinant perturbed in both diagonal
blocks is an even entire function. Orthogonality of the blocks gives
Gaussian growth without dividing by its central value. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "N" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ

def crossoverSchurPinBlockPencil (B C D E : M) (z : ℂ) : N :=
  Matrix.fromBlocks (z • D) B C (z • E)

theorem det_crossoverSchurPinBlockPencil_even (B C D E : M) (z : ℂ) :
    (crossoverSchurPinBlockPencil B C D E (-z)).det = (crossoverSchurPinBlockPencil B C D E z).det := by
  let J : N := Matrix.fromBlocks (1:M) 0 0 (-1:M)
  have hJ : J*J=1 := by simp [J,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have hS : J*(crossoverSchurPinBlockPencil B C D E z)*J= -(crossoverSchurPinBlockPencil B C D E (-z)) := by
    simp [J,crossoverSchurPinBlockPencil,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]
  have h := congrArg Matrix.det hS
  have hJJ : J.det*J.det=1 := by rw [← Matrix.det_mul,hJ,Matrix.det_one]
  have hSign : (-1:ℂ)^Fintype.card (ι ⊕ ι)=1 := by
    rw [Fintype.card_sum,← two_mul,pow_mul]
    norm_num
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_neg,hSign,one_mul,mul_right_comm,hJJ,one_mul] at h
  exact h.symm

theorem differentiable_det_crossoverSchurPinBlockPencil (B C D E : M) :
    Differentiable ℂ (fun z ↦ (crossoverSchurPinBlockPencil B C D E z).det) := by
  have hentry (i j : ι ⊕ ι) : Differentiable ℂ (fun z ↦ crossoverSchurPinBlockPencil B C D E z i j) := by
    rcases i with i|i <;> rcases j with j|j <;> first | exact differentiable_const _ | exact differentiable_id.mul_const _
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun p _ ↦ (Differentiable.fun_finsetProd fun j _ ↦ hentry (p j) j).const_mul _

theorem norm_det_crossoverSchurPinBlockPencil_le (B C D E : M) {x : ℝ}
    (hBase : ginibreComplexFrobeniusSq B+ginibreComplexFrobeniusSq C ≤ 2*(Fintype.card ι:ℝ))
    (hErr : ginibreComplexFrobeniusSq D+ginibreComplexFrobeniusSq E ≤ x) (z : ℂ) :
    ‖(crossoverSchurPinBlockPencil B C D E z).det‖ ≤ Real.exp (‖z‖^2*x/2) := by
  have he : ginibreComplexFrobeniusSq (crossoverSchurPinBlockPencil B C D E z) =
      ginibreComplexFrobeniusSq B+ginibreComplexFrobeniusSq C+‖z‖^2*(ginibreComplexFrobeniusSq D+ginibreComplexFrobeniusSq E) := by
    simp [ginibreComplexFrobeniusSq,crossoverSchurPinBlockPencil,Fintype.sum_sum_type,Finset.sum_add_distrib,
      Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum,mul_add]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
  rw [← Real.exp_nat_mul]
  apply (norm_det_le_exp_ginibreGramTrace _).trans
  rw [← ginibreComplexFrobeniusSq_eq_trace_re,he,Fintype.card_sum,Nat.cast_add]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith [mul_le_mul_of_nonneg_left hErr (sq_nonneg ‖z‖)]

theorem abs_normSq_det_crossoverSchurPinBlockPencil_sub_le (B C D E : M) {x : ℝ}
    (hBase : ginibreComplexFrobeniusSq B+ginibreComplexFrobeniusSq C ≤ 2*(Fintype.card ι:ℝ))
    (hErr : ginibreComplexFrobeniusSq D+ginibreComplexFrobeniusSq E ≤ x) :
    |‖(Matrix.fromBlocks D B C E).det‖^2-‖(Matrix.fromBlocks (0:M) B C (0:M)).det‖^2| ≤
      (2*(Real.exp (1/2)+1))*x*Real.exp x := by
  let f (z : ℂ) := (crossoverSchurPinBlockPencil B C D E z).det
  have hd := differentiable_det_crossoverSchurPinBlockPencil B C D E
  have hf := hasDerivAt_zero_of_even_entire f hd (det_crossoverSchurPinBlockPencil_even B C D E)
  have hx := (add_nonneg (ginibreComplexFrobeniusSq_nonneg D) (ginibreComplexFrobeniusSq_nonneg E)).trans hErr
  simpa only [f,crossoverSchurPinBlockPencil,one_smul,zero_smul] using
    abs_normSq_sub_le_of_flat_entire_gaussian_growth f hd hf hx (norm_det_crossoverSchurPinBlockPencil_le B C D E hBase hErr)

end NHBandPoisson
