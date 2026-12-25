module

public import NHBandPoisson.GinibreMatrixHeatEnergy
public import NHBandPoisson.GinibreSummedAngularLog
public import NHBandPoisson.GinibreGeometricMemoryMoments

/-! The decoded nonlinear squared-log mass is dominated by the total
step energy of the original compact heat chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ} {J : Type*} [Fintype J]
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem sum_sq_crossoverSourceCompact_log_le_energy
    (p : J ≃ J) {b C : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (hC : 0 ≤ C)
    (x : J → G) (ζ ξ : J → M)
    (hLog : ∀ i, (ζ i).IsHermitian)
    (hExp : ∀ i, (x i).val = ginibreMatrixExponential (Complex.I • ζ i))
    (hCut : ∀ i, ‖ζ i‖ ≤ Real.pi / ((k : ℝ) + 1))
    (hMem : ∀ i, ‖ξ i‖ ≤ C * ginibreGeometricMemory p b (fun j ↦ ‖ζ j‖) i) :
    (∑ i, ‖ξ i‖^2) ≤ ((C / (1-b))^2 * (((k : ℝ) * (Real.pi / 2))^2)) *
      ∑ i, ginibreAngularStepEnergy (x i) := by
  have hSize (i : J) : ginibreHilbertSchmidtSq (ζ i) ≤ Real.pi^2 := by
    have h := mul_le_mul_of_nonneg_left (hCut i) (Nat.cast_nonneg k)
    have hπ : (k : ℝ) * ‖ζ i‖ ≤ Real.pi := h.trans (by
      rw [← mul_div_assoc]
      refine (div_le_iff₀ (by positivity)).mpr ?_
      linarith only [Real.pi_pos])
    exact (ginibreHilbertSchmidtSq_le_operator (ζ i)).trans
      ((by rw [← mul_pow] : (k : ℝ)^2 * ‖ζ i‖^2 = ((k : ℝ) * ‖ζ i‖)^2).le.trans
        (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hπ 2))
  let Q := ((k : ℝ) * (Real.pi / 2))^2
  have hEnergy (i : J) : ‖ζ i‖^2 ≤ Q * ginibreAngularStepEnergy (x i) := by
    have h := pow_le_pow_left₀ (norm_nonneg (ζ i))
      (norm_ginibreHermitian_le_sqrt_angularStepEnergy (ζ i) (hLog i) (x i) (hExp i) (hSize i)) 2
    rw [mul_pow, Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)] at h
    exact h
  have hSquared := (sum_pow_ginibreGeometricMemory_bounds p hb hb' hC
    (fun i ↦ ‖ξ i‖) (fun i ↦ ‖ζ i‖) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hMem).1
  refine hSquared.trans ?_
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hEnergy i)
  rw [← Finset.mul_sum] at hSum
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSum (sq_nonneg (C / (1-b)))

end NHBandPoisson
