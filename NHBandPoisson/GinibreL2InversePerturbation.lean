module

public import NHBandPoisson.GinibreBandedInverse

/-! Small operator-norm perturbations preserve uniform invertibility. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

theorem isUnit_det_ginibrePerturbed_and_inverse_le
    (A₀ A : M) (hA₀ : IsUnit A₀.det) {ρ : ℝ} (hρ : ρ<1)
    (hSmall : ‖A₀⁻¹‖*‖A-A₀‖≤ρ) :
    IsUnit A.det ∧ ‖A⁻¹‖≤(1-ρ)⁻¹*‖A₀⁻¹‖ := by
  let T := -(A₀⁻¹*(A-A₀))
  let C := (1:M)-T
  have hT : ‖T‖≤ρ := by
    unfold T
    rw [norm_neg]
    exact (norm_mul_le _ _).trans hSmall
  have hC : IsUnit C.det := by
    apply (Matrix.isUnit_iff_isUnit_det C).mp
    change IsUnit ((1:M)-T)
    rw [← Units.val_oneSub T (hT.trans_lt hρ)]
    exact (Units.oneSub T (hT.trans_lt hρ)).isUnit
  have hFactor : A=A₀*C := by
    dsimp only [C,T]
    rw [sub_neg_eq_add,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hA₀,
      Matrix.one_mul,add_sub_cancel]
  have hInv : A⁻¹=C⁻¹*A₀⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hFactor,Matrix.mul_assoc A₀ C,← Matrix.mul_assoc C C⁻¹,
      Matrix.mul_nonsing_inv _ hC,Matrix.one_mul,Matrix.mul_nonsing_inv _ hA₀]
  constructor
  · rw [hFactor,Matrix.det_mul]
    exact hA₀.mul hC
  · rw [hInv]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_ginibreNeumannInverse_le T hρ hT) (norm_nonneg _))

end NHBandPoisson
