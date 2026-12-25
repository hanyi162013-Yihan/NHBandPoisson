module

public import NHBandPoisson.CrossoverAngularPairQuarticBound

/-! The real angular action at a bulk center has the exact quadratic
term for the defect precision and a uniform quartic error. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverBulkAngularPairQuadratic (q : ℝ) (X Y : M) : ℝ :=
  (2-q)/18*(ginibreHilbertSchmidtSq X+ginibreHilbertSchmidtSq Y)+(1-2*q)/9*(X*Y).trace.re

theorem crossoverBulkAngularPairQuadratic_zero (X Y : M) :
    crossoverBulkAngularPairQuadratic 0 X Y=crossoverAngularPairQuadratic X Y := by
  unfold crossoverBulkAngularPairQuadratic crossoverAngularPairQuadratic
  ring

def crossoverBulkOrdinaryAngularSiteWeight (q : ℝ) (n : ℕ) (A : M) : ℝ :=
  ‖A.det‖^n*Real.exp ((n:ℝ)*q*(A⁻¹-1).trace.re)

set_option maxHeartbeats 3600000 in
theorem exists_crossoverBulkOrdinaryAngularSiteWeight_le_pair_quartic (hk : 0<k) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ (X Y : M),
      X.IsHermitian → Y.IsHermitian → ginibreMatrixOperatorNorm X≤δ → ginibreMatrixOperatorNorm Y≤δ →
      ∀ q : ℝ,0≤q → q≤1 → ∀ n : ℕ,
      crossoverBulkOrdinaryAngularSiteWeight q n (ginibreOrdinaryAngularSiteMatrix X Y) ≤
        Real.exp (-(n:ℝ)*crossoverBulkAngularPairQuadratic q X Y+
          C*(n:ℝ)*(ginibreMatrixOperatorNorm X^4+ginibreMatrixOperatorNorm Y^4)) := by
  obtain ⟨δ,hδ,C,hC,H⟩ := exists_norm_ginibreAngularLogExpansion_le hk
  refine ⟨δ,C,hδ,hC,?_⟩
  intro X Y hX hY hx hy q hq hq₁ n
  let A := ginibreOrdinaryAngularSiteMatrix X Y
  have hLin : (ginibreAngularLogLinear q X Y).re=0 := by
    rw [ginibreAngularLogLinear_eq]
    have hTrX := ginibreHermitian_trace_im_eq_zero X hX
    have hTrY := ginibreHermitian_trace_im_eq_zero Y hY
    simp [Complex.mul_re,Complex.sub_re,Complex.sub_im,hTrX,hTrY]
  have hQuad : (ginibreAngularLogQuadratic q X Y).re= -crossoverBulkAngularPairQuadratic q X Y := by
    rw [ginibreAngularLogQuadratic_eq,trace_pow_two_ginibreHermitian_eq_hilbertSchmidt X hX,
      trace_pow_two_ginibreHermitian_eq_hilbertSchmidt Y hY]
    unfold crossoverBulkAngularPairQuadratic
    rw [Complex.sub_re,Complex.mul_re,Complex.mul_re]
    norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
    <;> ring
  have hCub := ginibreAngularLogCubic_re_eq_zero q X Y hX hY
  let r := max (ginibreMatrixOperatorNorm X) (ginibreMatrixOperatorNorm Y)
  have hr₀ : 0≤r := (norm_nonneg X).trans (le_max_left _ _)
  have hBound := H X Y r hr₀ (max_le hx hy) (le_max_left _ _) (le_max_right _ _) q hq hq₁
  change ‖Complex.log A.det+(q:ℂ)*(A⁻¹-1).trace -
    (ginibreAngularLogLinear q X Y+ginibreAngularLogQuadratic q X Y+ginibreAngularLogCubic q X Y)‖≤C*r^4 at hBound
  have hRem := (Complex.re_le_norm _).trans hBound
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    hLin,hQuad,hCub,zero_add,add_zero,sub_neg_eq_add] at hRem
  have hPow : r^4≤ginibreMatrixOperatorNorm X^4+ginibreMatrixOperatorNorm Y^4 := by
    unfold r
    rcases le_total (ginibreMatrixOperatorNorm X) (ginibreMatrixOperatorNorm Y) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg X) 4)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg Y) 4)
  have hLog : (Complex.log A.det).re+q*(A⁻¹-1).trace.re ≤
      -crossoverBulkAngularPairQuadratic q X Y+C*(ginibreMatrixOperatorNorm X^4+ginibreMatrixOperatorNorm Y^4) := by
    linarith only [hRem.trans (mul_le_mul_of_nonneg_left hPow hC.le)]
  change crossoverBulkOrdinaryAngularSiteWeight q n A≤_
  unfold crossoverBulkOrdinaryAngularSiteWeight
  by_cases hA : A.det=0
  · rcases n with _ | n
    · simp
    · simp only [hA,norm_zero,zero_pow (Nat.succ_ne_zero _),zero_mul]
      exact Real.exp_nonneg _
  · nth_rw 1 [← Complex.exp_log hA]
    rw [Complex.norm_exp,← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ = (n:ℝ)*((Complex.log A.det).re+q*(A⁻¹-1).trace.re) := by ring
      _ ≤ (n:ℝ)*(-crossoverBulkAngularPairQuadratic q X Y+C*
          (ginibreMatrixOperatorNorm X^4+ginibreMatrixOperatorNorm Y^4)) :=
        mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg n)
      _ = _ := by ring

end NHBandPoisson
