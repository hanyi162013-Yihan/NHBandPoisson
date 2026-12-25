module

public import NHBandPoisson.GinibreNormalCompressionCircle
public import NHBandPoisson.GinibreNormalCompressionCore
public import NHBandPoisson.GinibreUnitaryReindex

/-! Reindexing preserves the ambient norms and the inverse estimates,
so the normal-frame bound applies in the original site-edge coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

variable {F J : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype J] [DecidableEq J]
local notation "M" => Matrix I I ℂ

theorem norm_det_ginibreCompression_circle_le
    (A E₀ Δ : M) (U : ComplexUnitary I) (e : F ⊕ J ≃ I) (ω : ℂ) (hA : IsUnit A.det)
    (d : ℕ) {l : ℕ} (hl : 1 ≤ l) {C κ : ℝ} (hC : 1 ≤ C) (hκ : 0 ≤ κ)
    (hInv : ‖A⁻¹‖ ≤ C) (hTrace : ‖(A⁻¹*E₀).trace‖ ≤ C*κ)
    (hHS : ginibreComplexFrobeniusSq E₀ ≤ (C*κ)^2)
    (hRank : Δ.rank ≤ d*l) (hReset : ginibreComplexFrobeniusSq Δ ≤ (C^l*κ)^2) :
    let D := (2+C^2)*(Fintype.card F:ℝ)+C^4+C+1
    ‖((U.valᴴ*(A+ω • (E₀+Δ))*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
      ‖A.det‖*Real.exp ((4*D+(8+Real.log D)*d)*(1+(l:ℝ)^2+(‖ω‖*κ)^2)) := by
  intro D
  let B := A.submatrix e e
  let E := E₀.submatrix e e
  let G := Δ.submatrix e e
  let V := ginibreUnitaryReindex e.symm U
  have hB : IsUnit B.det := by simpa only [B,Matrix.det_submatrix_equiv_self] using hA
  have hBI : ‖B⁻¹‖ ≤ C := by
    simpa only [B,Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv] using hInv
  have hTE : ‖(B⁻¹*E).trace‖ ≤ C*κ := by
    simpa only [B,E,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv] using hTrace
  have hE : ginibreComplexFrobeniusSq E ≤ (C*κ)^2 := by
    simpa only [E,ginibreComplexFrobeniusSq_submatrix_equiv] using hHS
  have hG : G.rank ≤ d*l := by simpa only [G,Matrix.rank_submatrix] using hRank
  have hG' : ginibreComplexFrobeniusSq G ≤ (C^l*κ)^2 := by
    simpa only [G,ginibreComplexFrobeniusSq_submatrix_equiv] using hReset
  have h := norm_det_ginibreNormalCompression_circle_le B E G V ω hB d hl hC hκ hBI hTE hE hG hG'
  have hV : V.val=U.val.submatrix e e := rfl
  have hA' : B+ω • (E+G)=(A+ω • (E₀+Δ)).submatrix e e := rfl
  simpa only [hV,hA',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_submatrix,
    B,Matrix.det_submatrix_equiv_self,D] using h

end NHBandPoisson
