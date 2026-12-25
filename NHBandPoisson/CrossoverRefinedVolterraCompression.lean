module

public import NHBandPoisson.CrossoverRefinedVolterra
public import NHBandPoisson.CrossoverDeterminantGaussianReserve
public import NHBandPoisson.GinibreNormalCompressionCore

/-! The quadratic coefficient in a compressed Volterra determinant is
proportional to the maximum reset length. The finite-rank part uses only
the chosen Gaussian reserve. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem norm_det_ginibreCompression_le_gaussian_reserve
    {I F J : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [Nonempty F]
    [Fintype J] [DecidableEq J] (A E₀ Δ : Matrix I I ℂ) (U : ComplexUnitary I)
    (e : F⊕J≃I) (ω : ℂ) (hA : IsUnit A.det) (r : ℕ)
    {C S H B κ ε : ℝ} (hC : 0≤C) (hS : 0≤S) (hH : 0≤H) (hB : 1≤B)
    (hκ : 0≤κ) (hε : 0<ε) (hInv : ‖A⁻¹‖≤C)
    (hTrace : ‖(A⁻¹*E₀).trace‖≤S*κ)
    (hHS : ginibreComplexFrobeniusSq E₀≤H*κ^2) (hRank : Δ.rank≤r)
    (hReset : ginibreComplexFrobeniusSq Δ≤(B*κ)^2) :
    let y := ‖ω‖*κ
    ‖((U.valᴴ*(A+ω • (E₀+Δ))*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
      ‖A.det‖ * Real.exp (2*(2+C^2)*(Fintype.card F:ℝ) + (r:ℝ)*(7+Real.log ((1+C)*B))
        +(S+r)^2/(4*ε) + (2*C^2*H+ε)*y^2) := by
  intro y
  let A' := A.submatrix e e
  let E' := E₀.submatrix e e
  let Δ' := Δ.submatrix e e
  let U' := ginibreUnitaryReindex e.symm U
  let T := ginibreNormalizedBorderMain A' E' (ginibreNormalFrame U') ω
  let R : Matrix (F⊕(F⊕J)) (F⊕(F⊕J)) ℂ := ginibreNormalizedBorderReset A' Δ' ω
  have hy : 0≤y := mul_nonneg (norm_nonneg _) hκ
  have hA' : IsUnit A'.det := by simpa only [A',Matrix.det_submatrix_equiv_self] using hA
  have hAI : ‖A'⁻¹‖≤C := by
    simpa only [A',Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv] using hInv
  have hET : ‖(A'⁻¹*E').trace‖≤S*κ := by
    simpa only [A',E',Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv] using hTrace
  have hEF : ginibreComplexFrobeniusSq E'≤H*κ^2 := by
    simpa only [E',ginibreComplexFrobeniusSq_submatrix_equiv] using hHS
  have hΔF : ginibreComplexFrobeniusSq Δ'≤(B*κ)^2 := by
    simpa only [Δ',ginibreComplexFrobeniusSq_submatrix_equiv] using hReset
  have hRt : R.rank≤r := (rank_ginibreNormalizedBorderReset_le A' Δ' ω).trans
    (by simpa only [Δ',Matrix.rank_submatrix] using hRank)
  have hT : T.trace.re≤0+S*y := by
    dsimp only [T]
    rw [trace_ginibreNormalizedBorderMain,Complex.add_re,Complex.neg_re,Complex.natCast_re]
    have hh : (ω*(A'⁻¹*E').trace).re ≤ ‖ω‖*(S*κ) := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hET (norm_nonneg _)
    dsimp only [y]
    nlinarith only [hh,Nat.cast_nonneg (α:=ℝ) (Fintype.card F)]
  have hF : ginibreComplexFrobeniusSq T ≤ (2+C^2)*(Fintype.card F:ℝ)+(C^2*H)*y^2 := by
    apply (ginibreComplexFrobeniusSq_ginibreNormalizedBorderMain_le A' E' U' ω).trans
    calc
      _ ≤ (2+C^2)*(Fintype.card F:ℝ)+‖ω‖^2*C^2*(H*κ^2) := by
        gcongr
        exact ginibreComplexFrobeniusSq_nonneg _
      _ = _ := by dsimp only [y]; ring
  have hR : ‖R‖≤(1+C)*B*y := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (sq_norm_ginibreNormalizedBorderReset_le A' Δ' ω).trans
    calc
      _ ≤ ‖ω‖^2*C^2*(B*κ)^2 := by
        gcongr
        exact ginibreComplexFrobeniusSq_nonneg _
      _ = (C*B*y)^2 := by dsimp only [y]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by gcongr; linarith) 2
  have hCB : 1≤(1+C)*B := by
    have hh := mul_le_mul (show (1:ℝ)≤1+C by linarith) hB zero_le_one (by positivity : 0≤1+C)
    simpa only [one_mul] using hh
  have hb := norm_det_ginibreLowRank_le_gaussian_reserve T R hCB hε hT hF hRt hR
  have hU : U'.val=U.val.submatrix e e := rfl
  have he : A'+ω • (E'+Δ')=(A+ω • (E₀+Δ)).submatrix e e := rfl
  have hh := mul_le_mul_of_nonneg_left hb (norm_nonneg A'.det)
  rw [← norm_det_ginibreNormalCompression_eq A' E' Δ' U' ω hA'] at hh
  simpa only [hU,he,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_submatrix,
    A',Matrix.det_submatrix_equiv_self,zero_add,mul_assoc] using hh

end NHBandPoisson
