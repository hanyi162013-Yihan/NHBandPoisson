module

public import NHBandPoisson.ComplexWishartDeterminantMoments
public import NHBandPoisson.GinibreScaledWishart
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! The finite-width radial determinant moment is the product of the
gamma-pivot ratios after division by the Wishart width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_complexWishartLaw_rectangular_det_pow (n k p : ℕ) :
    (∫⁻ A, ENNReal.ofReal (A.det.re^p) ∂complexWishartLaw (n+k) k) =
      ∏ j ∈ Finset.range k, (((n+j+p).factorial:ℕ):ℝ≥0∞)/(n+j).factorial := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, Matrix.det_isEmpty, Complex.one_re, one_pow, ENNReal.ofReal_one,
      lintegral_const, measure_univ, mul_one, Finset.range_zero, Finset.prod_empty]
  | succ k ih =>
    change (∫⁻ A, ENNReal.ofReal (A.det.re^p) ∂complexWishartLaw (n+k+1) (k+1)) =
      ∏ j ∈ Finset.range (k+1), (((n+j+p).factorial:ℕ):ℝ≥0∞)/(n+j).factorial
    rw [lintegral_complexWishartLaw_det_pow_succ, ih, Finset.prod_range_succ, mul_comm]

private theorem ennreal_factorial_ratio_eq_prod (n p : ℕ) :
    (((n+p).factorial:ℕ):ℝ≥0∞)/n.factorial =
      ∏ j ∈ Finset.range p, ((n+1+j:ℕ):ℝ≥0∞) := by
  rw [← Nat.factorial_mul_ascFactorial, Nat.cast_mul, mul_comm,
    ENNReal.mul_div_cancel_right (by exact_mod_cast Nat.factorial_ne_zero n) (ENNReal.natCast_ne_top _),
    Nat.ascFactorial_eq_prod_range, Nat.cast_prod]

theorem lintegral_complexWishartLaw_rectangular_det_pow_eq_gammaPivots (n k p : ℕ) :
    (∫⁻ A, ENNReal.ofReal (A.det.re^p) ∂complexWishartLaw (n+k) k) =
      ∏ j : Fin k, ∏ b : Fin p, ((n+j.val+1+b.val:ℕ):ℝ≥0∞) := by
  rw [lintegral_complexWishartLaw_rectangular_det_pow]
  rw [← Fin.prod_univ_eq_prod_range (fun j ↦ (((n+j+p).factorial:ℕ):ℝ≥0∞)/(n+j).factorial)]
  exact Finset.prod_congr rfl fun j _ ↦
    (ennreal_factorial_ratio_eq_prod (n+j.val) p).trans
      (Fin.prod_univ_eq_prod_range (fun b ↦ ((n+j.val+1+b:ℕ):ℝ≥0∞)) p).symm

/-- The normalized moment polynomial in the reciprocal width. -/
def crossoverCenterWishartMomentPolynomial (k p : ℕ) (x : ℝ) : ℝ :=
  ∏ h : Fin k × Fin p, (1 + ((h.1.val:ℝ)+1+(h.2.val:ℝ)-(k:ℝ))*x)

set_option maxHeartbeats 4400000 in
theorem lintegral_ginibreScaledWishartLaw_center_det_pow
    (n k p : ℕ) (hW : 0<n+k) :
    let W := ((n+k:ℕ):ℝ)
    (∫⁻ A, ENNReal.ofReal (A.det.re^p) ∂ginibreScaledWishartLaw W (n+k) k) =
      ENNReal.ofReal (W⁻¹^(k*p))*(∏ j : Fin k, ∏ b : Fin p, ((n+j.val+1+b.val:ℕ):ℝ≥0∞)) := by
  intro W
  have hWr : 0<W := Nat.cast_pos.mpr hW
  have hMeas : Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ ENNReal.ofReal (A.det.re^p)) :=
    ((Complex.continuous_re.comp continuous_id.matrix_det).pow p).measurable.ennreal_ofReal
  have hScaleMeas : Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ (W⁻¹:ℝ) • A) :=
    (continuous_id.const_smul (W⁻¹:ℝ)).measurable
  unfold ginibreScaledWishartLaw
  rw [lintegral_map hMeas hScaleMeas]
  have hPoint (A : Matrix (Fin k) (Fin k) ℂ) :
      ENNReal.ofReal ((((W⁻¹:ℝ) • A).det.re)^p) =
        ENNReal.ofReal (W⁻¹^(k*p))*ENNReal.ofReal (A.det.re^p) := by
    rw [← Complex.coe_smul, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_pow, ← pow_mul,
      ENNReal.ofReal_mul (by positivity)]
  simp_rw [hPoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_complexWishartLaw_rectangular_det_pow_eq_gammaPivots]

set_option maxHeartbeats 4400000 in
theorem toReal_lintegral_ginibreScaledWishartLaw_center_det_pow
    (n k p : ℕ) (hW : 0<n+k) :
    let W := ((n+k:ℕ):ℝ)
    (∫⁻ A, ENNReal.ofReal (A.det.re^p) ∂ginibreScaledWishartLaw W (n+k) k).toReal =
      crossoverCenterWishartMomentPolynomial k p W⁻¹ := by
  intro W
  have hWr : 0<W := Nat.cast_pos.mpr hW
  rw [lintegral_ginibreScaledWishartLaw_center_det_pow n k p hW,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_prod]
  simp only [ENNReal.toReal_prod]
  unfold crossoverCenterWishartMomentPolynomial
  rw [Fintype.prod_prod_type]
  have hScale : W⁻¹^(k*p) = ∏ _i : Fin k, ∏ _j : Fin p, W⁻¹ := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  rw [hScale, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [ENNReal.toReal_natCast]
  push_cast
  have hn : W=((n:ℝ)+(k:ℝ)) := by unfold W; push_cast; rfl
  calc
    _ = (W+((i.val:ℝ)+1+(j.val:ℝ)-(k:ℝ)))*W⁻¹ := by rw [hn]; ring
    _ = _ := by rw [add_mul, mul_inv_cancel₀ hWr.ne']

end NHBandPoisson
