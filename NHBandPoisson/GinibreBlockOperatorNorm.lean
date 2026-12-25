module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A two-by-two block operator is bounded by the sum of its block norms. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

private theorem norm_eq_one_of_adjoint_mul_self
    (L : Matrix (I ⊕ I) I ℂ) (hL : Lᴴ*L=1) : ‖L‖=1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self L
  rw [hL,norm_one,← pow_two] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h.symm)

theorem l2_norm_ginibreFromBlocks_le (A B C D : M) :
    ‖Matrix.fromBlocks A B C D‖≤‖A‖+‖B‖+‖C‖+‖D‖ := by
  let L := Matrix.fromRows (1:M) (0:M)
  let R := Matrix.fromRows (0:M) (1:M)
  have hLv : Lᴴ=Matrix.fromCols (1:M) (0:M) := by
    simp [L,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose]
  have hRv : Rᴴ=Matrix.fromCols (0:M) (1:M) := by
    simp [R,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose]
  have hLL : Lᴴ*L=1 := by rw [hLv]; simp [L,Matrix.fromCols_mul_fromRows]
  have hRR : Rᴴ*R=1 := by rw [hRv]; simp [R,Matrix.fromCols_mul_fromRows]
  have hL : ‖L‖=1 := norm_eq_one_of_adjoint_mul_self L hLL
  have hR : ‖R‖=1 := norm_eq_one_of_adjoint_mul_self R hRR
  have hLA : ‖Lᴴ‖=1 := by rw [Matrix.l2_opNorm_conjTranspose,hL]
  have hRA : ‖Rᴴ‖=1 := by rw [Matrix.l2_opNorm_conjTranspose,hR]
  have hBlock : Matrix.fromBlocks A B C D = L*A*Lᴴ+L*B*Rᴴ+R*C*Lᴴ+R*D*Rᴴ := by
    rw [hLv,hRv]
    simp only [L,R,Matrix.fromRows_mul,Matrix.mul_fromCols,Matrix.one_mul,Matrix.mul_one,
      Matrix.zero_mul,Matrix.mul_zero]
    ext (i|i) (j|j) <;> simp
  have hTerm (S : Matrix (I ⊕ I) I ℂ) (T : Matrix I (I ⊕ I) ℂ) (X : M)
      (hS : ‖S‖=1) (hT : ‖T‖=1) : ‖S*X*T‖≤‖X‖ := by
    calc
      _ ≤ ‖S*X‖*‖T‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S‖*‖X‖)*‖T‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = _ := by rw [hS,hT,one_mul,mul_one]
  rw [hBlock]
  calc
    _ ≤ ‖L*A*Lᴴ+L*B*Rᴴ+R*C*Lᴴ‖+‖R*D*Rᴴ‖ := norm_add_le _ _
    _ ≤ ‖L*A*Lᴴ+L*B*Rᴴ‖+‖R*C*Lᴴ‖+‖R*D*Rᴴ‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ ‖L*A*Lᴴ‖+‖L*B*Rᴴ‖+‖R*C*Lᴴ‖+‖R*D*Rᴴ‖ :=
      add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
    _ ≤ _ := add_le_add (add_le_add (add_le_add (hTerm _ _ A hL hLA)
      (hTerm _ _ B hL hRA)) (hTerm _ _ C hR hLA)) (hTerm _ _ D hR hRA)

end NHBandPoisson
