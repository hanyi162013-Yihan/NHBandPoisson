module

public import NHBandPoisson.GinibreBorderPerturbationNorms

/-! A determinant on the compressed space is bounded on every complex
grade circle from the resolvent bounds on the ambient space. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F J : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype J] [DecidableEq J]
local notation "I" => F ⊕ J
local notation "M" => Matrix I I ℂ
local notation "N" => Matrix (F ⊕ I) (F ⊕ I) ℂ

theorem norm_det_ginibreNormalCompression_circle_le
    (A E₀ Δ : M) (U : ComplexUnitary I) (ω : ℂ) (hA : IsUnit A.det)
    (d : ℕ) {l : ℕ} (hl : 1 ≤ l) {C κ : ℝ} (hC : 1 ≤ C) (hκ : 0 ≤ κ)
    (hInv : ‖A⁻¹‖ ≤ C) (hTrace : ‖(A⁻¹*E₀).trace‖ ≤ C*κ)
    (hHS : ginibreComplexFrobeniusSq E₀ ≤ (C*κ)^2)
    (hRank : Δ.rank ≤ d*l) (hReset : ginibreComplexFrobeniusSq Δ ≤ (C^l*κ)^2) :
    let D := (2+C^2)*(Fintype.card F:ℝ)+C^4+C+1
    ‖((U.valᴴ*(A+ω • (E₀+Δ))*U.val).submatrix Sum.inr Sum.inr).det‖ ≤
      ‖A.det‖*Real.exp ((4*D+(8+Real.log D)*d)*(1+(l:ℝ)^2+(‖ω‖*κ)^2)) := by
  intro D
  let y := ‖ω‖*κ
  have hy : 0 ≤ y := mul_nonneg (norm_nonneg _) hκ
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have h4 : C^2 ≤ C^4 := pow_le_pow_right₀ hC (by decide)
  have hD₁ : 1 ≤ D := by
    unfold D
    linarith only [hC₀,sq_nonneg C,
      show 0 ≤ (2+C^2)*(Fintype.card F:ℝ) by positivity,show 0 ≤ C^4 by positivity]
  have hDC : C ≤ D := by
    unfold D
    linarith only [show 0 ≤ (2+C^2)*(Fintype.card F:ℝ) by positivity,show 0 ≤ C^4 by positivity]
  have hD₂ : C^2 ≤ D := h4.trans (by
    unfold D
    linarith only [hC₀,show 0 ≤ (2+C^2)*(Fintype.card F:ℝ) by positivity])
  have hT : (ginibreNormalizedBorderMain A E₀ (ginibreNormalFrame U) ω).trace.re ≤ D*(1+y) := by
    rw [trace_ginibreNormalizedBorderMain,Complex.add_re,Complex.neg_re,Complex.natCast_re]
    have h : (ω*(A⁻¹*E₀).trace).re ≤ ‖ω‖*(C*κ) :=
      (Complex.re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hTrace (norm_nonneg _))
    have hh : ‖ω‖*(C*κ) ≤ D*y := by
      rw [show ‖ω‖*(C*κ)=C*y by unfold y; ring]
      exact mul_le_mul_of_nonneg_right hDC hy
    have hdf : (0:ℝ) ≤ Fintype.card F := by positivity
    linarith only [h,hh,hdf,hD₁, mul_add D 1 y,mul_one D]
  have hInvsq : ‖A⁻¹‖^2 ≤ C^2 := pow_le_pow_left₀ (norm_nonneg _) hInv _
  have hF : ginibreComplexFrobeniusSq (ginibreNormalizedBorderMain A E₀ (ginibreNormalFrame U) ω) ≤
      D*(1+y^2) := by
    refine (ginibreComplexFrobeniusSq_ginibreNormalizedBorderMain_le A E₀ U ω).trans ?_
    calc
      _ ≤ (2+C^2)*(Fintype.card F:ℝ)+‖ω‖^2*C^2*(C*κ)^2 := by
        gcongr
        exact ginibreComplexFrobeniusSq_nonneg _
      _ = (2+C^2)*(Fintype.card F:ℝ)+C^4*y^2 := by unfold y; ring
      _ ≤ D*(1+y^2) := by
        rw [mul_add,mul_one]
        exact add_le_add (by unfold D; linarith only [hC₀,show 0 ≤ C^4 by positivity])
          (mul_le_mul_of_nonneg_right (by
            unfold D
            linarith only [hC₀,show 0 ≤ (2+C^2)*(Fintype.card F:ℝ) by positivity]) (sq_nonneg _))
  have hB : ‖ginibreNormalizedBorderReset (F:=F) (J:=J) A Δ ω‖ ≤ D^l*y := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (sq_norm_ginibreNormalizedBorderReset_le A Δ ω).trans ?_
    have hp : C*C^l ≤ D^l := by
      calc
        _ = C^(l+1) := (pow_succ' C l).symm
        _ ≤ C^(2*l) := pow_le_pow_right₀ hC (by omega)
        _ = (C^2)^l := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hD₂ _
    calc
      _ ≤ ‖ω‖^2*C^2*(C^l*κ)^2 := by
        gcongr
        exact ginibreComplexFrobeniusSq_nonneg _
      _ = ((C*C^l)*y)^2 := by unfold y; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hp hy) _
  exact norm_det_ginibreNormalCompression_reset_le A E₀ Δ U ω hA d l hD₁ hκ hT hF
    ((rank_ginibreNormalizedBorderReset_le A Δ ω).trans hRank) hB

end NHBandPoisson
