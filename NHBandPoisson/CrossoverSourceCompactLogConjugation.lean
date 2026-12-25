module

public import NHBandPoisson.GinibreSpectralHeatLogMoments
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! On a sufficiently small trace-invariant cutoff, the compact
principal logarithm is equivariant under every unitary conjugation. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

open scoped Matrix.Norms.Elementwise in
private theorem ginibreMatrixOperatorNorm_crossoverSource_unitary_le (u : U) :
    ginibreMatrixOperatorNorm u.val ≤ (k : ℝ) := by
  have h : ‖u.val‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr
    (norm_complexUnitary_entry_le_one u)
  exact (ginibreMatrixOperatorNorm_le _).trans
    ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (mul_one _))

open scoped Matrix.Norms.Operator

set_option maxHeartbeats 1600000 in
theorem exists_crossoverSourceCompactLog_conj_radius (k : ℕ) :
    ∃ s > 0, ∀ (ε : ℝ) (ζ : ComplexUnitary (Fin k) → Matrix (Fin k) (Fin k) ℂ),
      (∀ u, ginibreAngularStepEnergy u < ε → ζ u = ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u) = u.val) →
      (∀ u, ε ≤ ginibreAngularStepEnergy u → ζ u = 0) → (∀ u, ‖ζ u‖ ≤ s) →
      ∀ u v, ζ (u * v * u⁻¹) = u.val * ζ v * u.valᴴ := by
  obtain ⟨r, hr, hLoc⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_ginibreMatrixLogNear_exp (k := k))
  let s := r / ((k : ℝ)^2 + 1)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s, hs, ?_⟩
  intro ε ζ hLog hZero hSize u v
  let w := u * v * u⁻¹
  have hw : ginibreAngularStepEnergy w = ginibreAngularStepEnergy v :=
    ginibreAngularStepEnergy_conj u v
  by_cases hv : ginibreAngularStepEnergy v < ε
  swap
  · rw [hZero v (le_of_not_gt hv), hZero w (hw.symm ▸ le_of_not_gt hv),
      Matrix.mul_zero, Matrix.zero_mul]
  have hSmall : ginibreAngularStepEnergy w < ε := hw.symm ▸ hv
  let A := Complex.I • ζ v
  let B := u.val * A * u.valᴴ
  have hA : ‖A‖ ≤ s := by simpa only [A, norm_smul, Complex.norm_I, one_mul] using hSize v
  have hU : ‖u.val‖ ≤ (k : ℝ) := ginibreMatrixOperatorNorm_crossoverSource_unitary_le u
  have hU' : ‖u.valᴴ‖ ≤ (k : ℝ) := ginibreMatrixOperatorNorm_crossoverSource_unitary_le u⁻¹
  have hB : ‖B‖ < r := by
    have h := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_mul_le u.val A) (norm_nonneg u.valᴴ))
    have hB₀ : ‖B‖ ≤ (k : ℝ)^2 * s :=
      h.trans ((by gcongr : ‖u.val‖ * ‖A‖ * ‖u.valᴴ‖ ≤ (k : ℝ) * s * (k : ℝ)).trans_eq
        (by ring))
    have hEq : ((k : ℝ)^2 + 1) * s = r := by unfold s; field_simp
    exact hB₀.trans_lt (by linarith only [hEq, hs])
  have hUU : u.val * u.valᴴ = 1 := Unitary.mul_star_self_of_mem u.property
  have hInv : u.val⁻¹ = u.valᴴ := Matrix.inv_eq_right_inv hUU
  have hUnit : IsUnit u.val := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hUU)
  have hExp : ginibreMatrixExponential B = w.val := by
    unfold B ginibreMatrixExponential
    rw [← hInv, Matrix.exp_conj _ _ hUnit, ← ginibreMatrixExponential]
    change u.val * ginibreMatrixExponential (Complex.I • ζ v) * u.val⁻¹ = w.val
    rw [(hLog v hv).2, hInv]
    rfl
  have hBall : B ∈ Metric.ball (0 : Matrix (Fin k) (Fin k) ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hB
  have hLeft := hLoc B hBall
  rw [hExp] at hLeft
  change ζ w = u.val * ζ v * u.valᴴ
  rw [(hLog w hSmall).1, ginibreHermitianLogNear, hLeft]
  unfold B A
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  simp

end NHBandPoisson
