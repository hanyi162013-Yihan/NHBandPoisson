module

public import NHBandPoisson.CrossoverConeFactorDriftComparison

/-! The Cholesky factor readout is uniformly Lipschitz in the Gram
matrix near the identity. -/

public noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 1800000 in
theorem frobenius_norm_crossoverConeLowerFactor_sub_le_two_gram {k : ℕ} (A B : M[k])
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular)
    (hAD : ∀ i, star (A i i)=A i i) (hBD : ∀ i, star (B i i)=B i i)
    (hNear : ‖A-1‖ + ‖B-1‖ ≤ 1/2) :
    ‖A-B‖ ≤ 2*‖A*Aᴴ-B*Bᴴ‖ := by
  let D := A-1
  let E := B-1
  let T := crossoverCholeskyTangentFromHermitian k
  let G := A*Aᴴ-B*Bᴴ
  let H := D*Dᴴ-E*Eᴴ
  let V := A-B
  have hV : V = D-E := by unfold V D E; abel
  have hId : V = T G-T H := by
    have h₁ := crossoverConeCholeskyFactor_displacement_eq A hA hAD
    have h₂ := crossoverConeCholeskyFactor_displacement_eq B hB hBD
    rw [hV]
    unfold D E
    conv_lhs => rw [h₁,h₂]
    unfold T G H D E
    have hEq : A*Aᴴ-B*Bᴴ = (A*Aᴴ-1)-(B*Bᴴ-1) := by abel
    rw [hEq]
    simp_rw [crossoverCholeskyTangentFromHermitian_sub]
    abel
  have hH : ‖H‖ ≤ (‖D‖+‖E‖)*‖V‖ := by
    have hEq : H = D*Vᴴ+V*Eᴴ := by
      rw [hV,Matrix.conjTranspose_sub]
      unfold H
      noncomm_ring
    rw [hEq]
    have h₁ := frobenius_norm_mul D Vᴴ
    have h₂ := frobenius_norm_mul V Eᴴ
    rw [frobenius_norm_conjTranspose] at h₁ h₂
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hNear' : ‖D‖+‖E‖ ≤ (1:ℝ)/2 := hNear
  have hSmall : ‖H‖ ≤ (1/2)*‖V‖ :=
    hH.trans (mul_le_mul_of_nonneg_right hNear' (norm_nonneg V))
  have hBnd : ‖V‖ ≤ ‖G‖+(1/2)*‖V‖ := by
    calc
      _ = ‖T G-T H‖ := congrArg norm hId
      _ ≤ ‖T G‖+‖T H‖ := norm_sub_le _ _
      _ ≤ ‖G‖+‖H‖ := add_le_add
        (frobenius_norm_crossoverCholeskyTangentFromHermitian_le _)
        (frobenius_norm_crossoverCholeskyTangentFromHermitian_le _)
      _ ≤ _ := add_le_add le_rfl hSmall
  change ‖V‖ ≤ 2*‖G‖
  linarith only [hBnd]

end NHBandPoisson
