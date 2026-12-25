module

public import NHBandPoisson.GinibreOrdinaryAngularWeight
public import NHBandPoisson.GinibreAngularInverseLinear
public import NHBandPoisson.GinibreCyclicAngularPenalty

/-! The real action of one intact angular pair at the spectral
origin has the exact quadratic precision and a fourth-order error. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J" => Fin (l + 1)

def crossoverAngularPairQuadratic (X Y : M) : ℝ :=
  (ginibreHilbertSchmidtSq X + ginibreHilbertSchmidtSq Y + (X * Y).trace.re) / 9

set_option maxHeartbeats 3000000 in
theorem exists_norm_ginibreOrdinaryAngularSite_det_pow_le_pair_quartic (hk : 0 < k) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (X Y : M),
      X.IsHermitian → Y.IsHermitian →
      ginibreMatrixOperatorNorm X ≤ δ → ginibreMatrixOperatorNorm Y ≤ δ → ∀ n : ℕ,
      ‖(ginibreOrdinaryAngularSiteMatrix X Y).det‖ ^ n ≤
        Real.exp (-(n : ℝ) * crossoverAngularPairQuadratic X Y +
          C * (n : ℝ) * (ginibreMatrixOperatorNorm X^4 + ginibreMatrixOperatorNorm Y^4)) := by
  obtain ⟨δ, hδ, C, hC, H⟩ := exists_norm_ginibreAngularLogExpansion_le hk
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro X Y hX hY hδX hδY n
  let Z := ginibreOrdinaryAngularSiteMatrix X Y
  have hLin : (ginibreAngularLogLinear 0 X Y).re = 0 := by
    rw [ginibreAngularLogLinear_eq]
    have hTrX := ginibreHermitian_trace_im_eq_zero X hX
    have hTrY := ginibreHermitian_trace_im_eq_zero Y hY
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, hTrX, hTrY]
  have hQuad : (ginibreAngularLogQuadratic 0 X Y).re = -crossoverAngularPairQuadratic X Y := by
    rw [ginibreAngularLogQuadratic_eq, trace_pow_two_ginibreHermitian_eq_hilbertSchmidt X hX,
      trace_pow_two_ginibreHermitian_eq_hilbertSchmidt Y hY]
    unfold crossoverAngularPairQuadratic
    simp [Complex.mul_re]
    ring
  have hCub := ginibreAngularLogCubic_re_eq_zero 0 X Y hX hY
  let r := max (ginibreMatrixOperatorNorm X) (ginibreMatrixOperatorNorm Y)
  have hr₀ : 0 ≤ r := (norm_nonneg X).trans (le_max_left _ _)
  have hr₁ : r ≤ δ := max_le hδX hδY
  have hBound := H X Y r hr₀ hr₁ (le_max_left _ _) (le_max_right _ _) 0 le_rfl zero_le_one
  change ‖Complex.log Z.det + (0 : ℂ) * (Z⁻¹ - 1).trace -
    (ginibreAngularLogLinear 0 X Y + ginibreAngularLogQuadratic 0 X Y + ginibreAngularLogCubic 0 X Y)‖ ≤ C * r^4 at hBound
  simp only [zero_mul, add_zero] at hBound
  have hRem := (Complex.re_le_norm _).trans hBound
  simp only [Complex.sub_re, Complex.add_re, hLin, hQuad, hCub, zero_add, add_zero, sub_neg_eq_add] at hRem
  have hPow : r^4 ≤ ginibreMatrixOperatorNorm X^4 + ginibreMatrixOperatorNorm Y^4 := by
    unfold r
    rcases le_total (ginibreMatrixOperatorNorm X) (ginibreMatrixOperatorNorm Y) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg X) 4)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg Y) 4)
  have hLog : (Complex.log Z.det).re ≤ -crossoverAngularPairQuadratic X Y +
      C * (ginibreMatrixOperatorNorm X^4 + ginibreMatrixOperatorNorm Y^4) := by
    have h := hRem.trans (mul_le_mul_of_nonneg_left hPow hC.le)
    linarith only [h]
  change ‖Z.det‖^n ≤ _
  by_cases hZ : Z.det = 0
  · rcases n with _ | n
    · simp
    · simp only [hZ, norm_zero, zero_pow (Nat.succ_ne_zero _)]
      exact Real.exp_nonneg _
  · rw [← Complex.exp_log hZ, Complex.norm_exp, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (n : ℝ) * (-crossoverAngularPairQuadratic X Y +
          C * (ginibreMatrixOperatorNorm X^4 + ginibreMatrixOperatorNorm Y^4)) :=
        mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg n)
      _ = _ := by ring

theorem ginibreRingRadialAngularFactor_eq_exponential_of_pair (hL : 3 ≤ l + 1) (Y : J → U) (i : J)
    (X Z : M) (hX : X.IsHermitian) (hZ : Z.IsHermitian)
    (hPrev : ginibreRingAngularIncrement Y ((finRotate (l + 1)).symm i) = ginibreHermitianExponential X hX)
    (hNext : ginibreRingAngularIncrement Y i = ginibreHermitianExponential Z hZ) :
    ginibreRingRadialAngularFactor Y i = ginibreOrdinaryAngularSiteMatrix X Z := by
  let p := (finRotate (l + 1)).symm i
  let t := ginibreHermitianExponential Z hZ
  have hp : (Y p)⁻¹ * Y i = ginibreHermitianExponential X hX := by
    simpa only [ginibreRingAngularIncrement, Equiv.apply_symm_apply] using hPrev
  have hn : (Y (finRotate (l + 1) i))⁻¹ * Y i = t⁻¹ := by
    change (Y (finRotate (l + 1) i))⁻¹ * Y i = (ginibreHermitianExponential Z hZ)⁻¹
    rw [← hNext]
    simp [ginibreRingAngularIncrement]
  have hInv : (t⁻¹).val = ginibreMatrixExponential ((-Complex.I) • Z) := by
    have h := Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem t.property)
    change t.val⁻¹ = (t⁻¹).val at h
    rw [← h]
    change (ginibreMatrixExponential (Complex.I • Z))⁻¹ = _
    rw [ginibreMatrixExponential_nonsing_inv, neg_smul]
  have h := ginibreRingRadialAngularFactor_sub_one_eq hL Y i
  change ginibreRingRadialAngularFactor Y i - 1 =
    (1/3:ℂ) • (((Y p)⁻¹*Y i).val - 1 + (((Y (finRotate (l+1) i))⁻¹*Y i).val - 1)) at h
  rw [hp, hn, hInv] at h
  change ginibreRingRadialAngularFactor Y i - 1 = ginibreAngularExponentialDeviation X Z at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end NHBandPoisson
