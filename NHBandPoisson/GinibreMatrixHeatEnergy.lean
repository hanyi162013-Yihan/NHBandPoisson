module

public import NHBandPoisson.GinibreMatrixHeatLocalLog
public import NHBandPoisson.GinibreHeatAngularEnergy
public import NHBandPoisson.GinibreSummedAngularLog

/-! A Hermitian exponential in the principal ball has
Hilbert–Schmidt energy comparable to the squared chordal distance. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreAngularStepEnergy_hermitian_exponential_bounds
    (X : M) (hX : X.IsHermitian) (u : U)
    (hu : u.val=ginibreMatrixExponential (Complex.I • X))
    (hBound : ginibreHilbertSchmidtSq X≤Real.pi^2) :
    (4/Real.pi^2)*ginibreHilbertSchmidtSq X≤ginibreAngularStepEnergy u ∧
      ginibreAngularStepEnergy u≤ginibreHilbertSchmidtSq X := by
  let θ := hX.eigenvalues
  have hS : ginibreHilbertSchmidtSq X=∑ i : Fin k, (θ i)^2 :=
    ginibreHilbertSchmidtSq_hermitian_eigenvalues X hX
  have hθ (i : Fin k) : |θ i|≤Real.pi := by
    have h := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j)) (Finset.mem_univ i)).trans
      (hS ▸ hBound)
    exact (sq_le_sq₀ (abs_nonneg (θ i)) Real.pi_pos.le).mp (by simpa only [sq_abs] using h)
  rw [ginibreHermitian_exp_eq_unitary_angle_orbit X hX u hu,ginibreAngularStepEnergy_conj,hS]
  exact ginibreAngularStepEnergy_principal_bounds θ hθ

theorem ginibreHilbertSchmidtSq_le_angularStepEnergy
    (X : M) (hX : X.IsHermitian) (u : U)
    (hu : u.val=ginibreMatrixExponential (Complex.I • X))
    (hBound : ginibreHilbertSchmidtSq X≤Real.pi^2) :
    ginibreHilbertSchmidtSq X≤(Real.pi/2)^2*ginibreAngularStepEnergy u := by
  have h := (ginibreAngularStepEnergy_hermitian_exponential_bounds X hX u hu hBound).1
  apply le_of_mul_le_mul_left ?_ (show 0<4/Real.pi^2 by positivity)
  convert h using 1
  field_simp [Real.pi_ne_zero]
  ring

theorem norm_ginibreHermitian_le_sqrt_angularStepEnergy
    (X : M) (hX : X.IsHermitian) (u : U) (hu : u.val=ginibreMatrixExponential (Complex.I • X))
    (hBound : ginibreHilbertSchmidtSq X≤Real.pi^2) :
    ‖X‖≤((k:ℝ)*(Real.pi/2))*Real.sqrt (ginibreAngularStepEnergy u) := by
  have h := Real.sqrt_le_sqrt (ginibreHilbertSchmidtSq_le_angularStepEnergy X hX u hu hBound)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at h
  exact (ginibreMatrixOperatorNorm_le_hilbertSchmidt X).trans
    ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)).trans_eq (by ring))

end NHBandPoisson
