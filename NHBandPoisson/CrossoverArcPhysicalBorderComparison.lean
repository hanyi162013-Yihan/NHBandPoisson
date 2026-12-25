module

public import NHBandPoisson.CrossoverArcRegularizedDeterminant
public import NHBandPoisson.GinibreResidualBlockNorms

/-! A physical bordered determinant with an arbitrary weighted normal
has a regularized determinant comparison on the invertible base. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
local notation "M" => Matrix I I ℂ
local notation "D" => Matrix (I⊕I) N ℂ

def crossoverArcPhysicalNormalizedBorder (B C S : M) (G : D) : Matrix ((I⊕I)⊕N) ((I⊕I)⊕N) ℂ :=
  let A := Matrix.fromBlocks B⁻¹ 0 0 C⁻¹
  Matrix.fromBlocks (A*ginibreResidualOffDiagonal S) (A*G) Gᴴ (-(1:Matrix N N ℂ))

theorem trace_crossoverArcPhysicalNormalizedBorder (B C S : M) (G : D) :
    (crossoverArcPhysicalNormalizedBorder B C S G).trace=-(Fintype.card N:ℂ) := by
  simp only [crossoverArcPhysicalNormalizedBorder,ginibreResidualOffDiagonal,Matrix.fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,ginibreTrace_fromBlocks,Matrix.trace_zero,
    Matrix.trace_neg,Matrix.trace_one]

theorem det_crossoverArcPhysicalBorder_eq_det₂
    (B C S : M) (G : D) (hB : IsUnit B.det) (hC : IsUnit C.det) :
    let A := Matrix.fromBlocks B 0 0 C
    let K := crossoverArcPhysicalNormalizedBorder B C S G
    (Matrix.fromBlocks (A+ginibreResidualOffDiagonal S) G Gᴴ (0:Matrix N N ℂ)).det=
      (B.det*C.det*Complex.exp (-(Fintype.card N:ℂ)))*crossoverFiniteDet₂ K := by
  intro A K
  let A' := Matrix.fromBlocks B⁻¹ 0 0 C⁻¹
  let P := Matrix.fromBlocks A 0 0 (1:Matrix N N ℂ)
  have hInv : A*A'=1 := by
    simp only [A,A',Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      Matrix.mul_nonsing_inv _ hB,Matrix.mul_nonsing_inv _ hC,Matrix.fromBlocks_one]
  have hMat : P*(1+K)=Matrix.fromBlocks (A+ginibreResidualOffDiagonal S) G Gᴴ (0:Matrix N N ℂ) := by
    change Matrix.fromBlocks A 0 0 (1:Matrix N N ℂ)*
      (1+Matrix.fromBlocks (A'*ginibreResidualOffDiagonal S) (A'*G) Gᴴ (-1))=_
    rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_add,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_add,← Matrix.mul_assoc A A',hInv,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,add_neg_cancel]
  have hP : P.det=B.det*C.det := by
    simp only [P,A,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  rw [← hMat,Matrix.det_mul,hP,crossoverFiniteDet₂]
  change B.det*C.det*(1+K).det=B.det*C.det*Complex.exp (-(Fintype.card N:ℂ))*
    ((1+K).det*Complex.exp (-K.trace))
  rw [trace_crossoverArcPhysicalNormalizedBorder,neg_neg]
  rw [show B.det*C.det*Complex.exp (-(Fintype.card N:ℂ))*((1+K).det*Complex.exp (Fintype.card N:ℂ))=
    B.det*C.det*(1+K).det*(Complex.exp (-(Fintype.card N:ℂ))*Complex.exp (Fintype.card N:ℂ)) by ring,
    ← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

theorem ginibreComplexFrobeniusSq_crossoverArcPhysicalNormalizedBorder_sub_le
    (B C S T : M) (G : D) :
    let A := Matrix.fromBlocks B⁻¹ 0 0 C⁻¹
    ginibreComplexFrobeniusSq (crossoverArcPhysicalNormalizedBorder B C S G-
      crossoverArcPhysicalNormalizedBorder B C T G)≤‖A‖^2*(2*ginibreComplexFrobeniusSq (S-T)) := by
  intro A
  have hSub : ginibreResidualOffDiagonal S-ginibreResidualOffDiagonal T=ginibreResidualOffDiagonal (S-T) := by
    ext (i|i) (j|j) <;> simp [ginibreResidualOffDiagonal,Matrix.conjTranspose_sub]
    ring
  have hK : crossoverArcPhysicalNormalizedBorder B C S G-crossoverArcPhysicalNormalizedBorder B C T G=
      Matrix.fromBlocks (A*ginibreResidualOffDiagonal (S-T)) 0 0 (0:Matrix N N ℂ) := by
    change Matrix.fromBlocks (A*ginibreResidualOffDiagonal S) (A*G) Gᴴ (-(1:Matrix N N ℂ))-
      Matrix.fromBlocks (A*ginibreResidualOffDiagonal T) (A*G) Gᴴ (-(1:Matrix N N ℂ))=_
    have hDiff : A*ginibreResidualOffDiagonal S-A*ginibreResidualOffDiagonal T=
        A*ginibreResidualOffDiagonal (S-T) := by rw [← Matrix.mul_sub,hSub]
    ext (i|i) (j|j)
    · exact congrFun (congrFun hDiff i) j
    · simp
    · simp
    · simp
  rw [hK]
  have hBlock : ginibreComplexFrobeniusSq (Matrix.fromBlocks (A*ginibreResidualOffDiagonal (S-T)) 0 0
      (0:Matrix N N ℂ))=ginibreComplexFrobeniusSq (A*ginibreResidualOffDiagonal (S-T)) := by
    simp only [ginibreComplexFrobeniusSq,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0),
      Finset.sum_const_zero,add_zero]
  rw [hBlock,← ginibreComplexFrobeniusSq_residualOffDiagonal]
  exact ginibreComplexFrobeniusSq_mul_le _ _

theorem norm_det_crossoverArcPhysicalBorder_sub_le
    (B C S T : M) (G : D) (hB : IsUnit B.det) (hC : IsUnit C.det) {H : ℝ}
    (hS : ginibreComplexFrobeniusSq (crossoverArcPhysicalNormalizedBorder B C S G)≤H)
    (hT : ginibreComplexFrobeniusSq (crossoverArcPhysicalNormalizedBorder B C T G)≤H) :
    let A := Matrix.fromBlocks B 0 0 C
    let D₀ := Matrix.fromBlocks B⁻¹ 0 0 C⁻¹
    let F (X : M) := (Matrix.fromBlocks (A+ginibreResidualOffDiagonal X) G Gᴴ (0:Matrix N N ℂ)).det
    ‖F S-F T‖≤‖B.det*C.det*Complex.exp (-(Fintype.card N:ℂ))‖*
      (Real.exp (4*H+1)*Real.sqrt (‖D₀‖^2*(2*ginibreComplexFrobeniusSq (S-T)))) := by
  intro A D₀ F
  dsimp only [F]
  rw [det_crossoverArcPhysicalBorder_eq_det₂ B C S G hB hC,
    det_crossoverArcPhysicalBorder_eq_det₂ B C T G hB hC,← mul_sub,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_crossoverFiniteDet₂_sub_le _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.exp_nonneg _))
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.sqrt_le_sqrt (ginibreComplexFrobeniusSq_crossoverArcPhysicalNormalizedBorder_sub_le B C S T G)

end NHBandPoisson
