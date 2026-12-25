module

public import NHBandPoisson.CrossoverArcOrdinaryMomentReadout

/-! The ordinary principal-cofactor ratio equals the bordered
determinant ratio in any invertible frame at the pin. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

theorem crossoverArcPinnedCofactor_diagonal_eq_ordinarySum
    (Y Q : M) (j : I) (b : I→ℂ) (hPin : ∀ i,(Y*Q) i j=0) :
    crossoverArcPinnedCofactor Y Q (Matrix.diagonal b) j=
      crossoverArcOrdinaryPinCofactorSum Y b*Q.det := by
  let D := Matrix.diagonal b
  let F (t : ℂ) := (Y+t • D)*Q
  have hLinear (i k : I) : HasDerivAt (fun t : ℂ ↦ F t i k) ((D*Q) i k) 0 := by
    have h := ((hasDerivAt_id (0:ℂ)).mul_const ((D*Q) i k)).const_add ((Y*Q) i k)
    simpa only [F,Matrix.add_mul,Matrix.smul_mul,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,id_eq,one_mul] using h
  have hF₀ : F 0=Y*Q := by simp [F]
  have hDet := hasDerivAt_det_of_zero_column 0 j hLinear (by rw [hF₀]; exact hPin)
  rw [hF₀] at hDet
  change HasDerivAt (fun t : ℂ ↦ (F t).det) (crossoverArcPinnedCofactor Y Q D j) 0 at hDet
  have hOrdinary : HasDerivAt (fun t : ℂ ↦ (F t).det)
      (crossoverArcOrdinaryPinCofactorSum Y b*Q.det) 0 := by
    simpa only [F,D,Matrix.det_mul,sub_zero,crossoverArcOrdinaryPinCofactorSum] using
      (hasDerivAt_crossoverArc_det_diagonalCurve Y b (0:ℂ)).mul_const Q.det
  exact hDet.unique hOrdinary

theorem crossoverArcOrdinaryPinCofactorRatio_eq_bordered
    (Y Q : M) (j : I) (b : I→ℂ) (hQ : Q.det≠0) (hPin : ∀ i,(Y*Q) i j=0) :
    crossoverArcOrdinaryPinCofactorRatio Y b=
      crossoverArcPinnedCofactor Y Q (Matrix.diagonal b) j/crossoverArcPinnedCofactor Y Q 1 j := by
  have hOne : Matrix.diagonal (fun _ : I ↦ (1:ℂ))=(1:M) := by
    ext i k
    simp [Matrix.diagonal_apply,Matrix.one_apply]
  rw [← hOne,crossoverArcPinnedCofactor_diagonal_eq_ordinarySum Y Q j b hPin,
    crossoverArcPinnedCofactor_diagonal_eq_ordinarySum Y Q j (fun _ ↦ 1) hPin]
  exact (mul_div_mul_right _ _ hQ).symm

end NHBandPoisson
