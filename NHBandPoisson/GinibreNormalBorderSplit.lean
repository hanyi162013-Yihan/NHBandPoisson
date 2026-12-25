module

public import NHBandPoisson.GinibreNormalBorder
public import NHBandPoisson.GinibreNormalCompressionCore
public import NHBandPoisson.GinibreResidualCircleExponent

/-! The normalized border splits into a term controlled by trace and
Frobenius norm and a term controlled by rank and operator norm. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F J : Type*} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
local notation "I" => F ⊕ J
local notation "M" => Matrix I I ℂ
local notation "D" => Matrix I F ℂ
local notation "N" => Matrix (F ⊕ I) (F ⊕ I) ℂ

theorem norm_det_ginibreNormalCompression_reset_le [Nonempty F]
    (A E₀ Δ : M) (U : ComplexUnitary I) (ω : ℂ) (hA : IsUnit A.det)
    (d l : ℕ) {C κ : ℝ} (hC : 1 ≤ C) (hκ : 0 ≤ κ)
    (hTrace : (ginibreNormalizedBorderMain A E₀ (ginibreNormalFrame U) ω).trace.re ≤ C*(1+‖ω‖*κ))
    (hHS : ginibreComplexFrobeniusSq (ginibreNormalizedBorderMain A E₀ (ginibreNormalFrame U) ω)
      ≤ C*(1+(‖ω‖*κ)^2))
    (hRank : (ginibreNormalizedBorderReset A Δ ω).rank ≤ d*l)
    (hOp : ‖ginibreNormalizedBorderReset A Δ ω‖ ≤ C^l*(‖ω‖*κ)) :
    ‖((U.valᴴ*(A+ω • (E₀+Δ))*U.val).submatrix Sum.inr Sum.inr).det‖ ≤
      ‖A.det‖*Real.exp ((4*C+(8+Real.log C)*d)*(1+(l:ℝ)^2+(‖ω‖*κ)^2)) := by
  rw [norm_det_ginibreNormalCompression_eq A E₀ Δ U ω hA]
  exact mul_le_mul_of_nonneg_left
    (norm_det_ginibreLowRank_reset_le _ _ d l hC (mul_nonneg (norm_nonneg _) hκ) hTrace hHS hRank hOp)
    (norm_nonneg _)

end NHBandPoisson
