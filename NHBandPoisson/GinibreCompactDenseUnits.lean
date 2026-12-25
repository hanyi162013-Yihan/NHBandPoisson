module

public import NHBandPoisson.GinibreFlatCompactNormalization
public import NHBandPoisson.GinibreDenseCalibration

/-! The radial and compact normalizations reproduce the dense moment exactly. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem ginibreWishartTiltMass_toReal_eq_denseMoment
    (k n : ℕ) {W : ℕ} (hW : 0<W) :
    (ginibreWishartTiltMass W k n).toReal=ginibreDenseMoment n k W := by
  rw [ginibreWishartTiltMass,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp only [ginibreDenseMoment,ginibreFlatFactorialMoment,complexWishartDeterminantTiltMass,
    ENNReal.toReal_prod,ENNReal.toReal_div,ENNReal.toReal_natCast,Nat.add_comm n]

theorem ginibreDenseMoment_eq_radial_factorialRatio
    (n L k : ℕ) {W : ℕ} (hW : 0<W) (hL : 0<L) :
    (ginibreDenseMoment n k W)^L*ginibreFlatCompactFactorialRatio n L k =
      ginibreDenseMoment (n*L) k (W*L) := by
  have hw : (W:ℝ)≠0 := Nat.cast_ne_zero.mpr hW.ne'
  have hl : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr hL.ne'
  have hM := (ginibreFlatFactorialMoment_pos n k).ne'
  unfold ginibreDenseMoment ginibreFlatCompactFactorialRatio
  rw [mul_pow,← pow_mul,Nat.cast_mul,mul_inv_rev,mul_pow,← Nat.mul_assoc]
  field_simp
  rw [mul_assoc,← mul_pow,one_div,mul_inv_cancel₀ hl,one_pow,mul_one]

theorem ginibreOrdinaryCompact_denseUnits (n l k : ℕ) {W : ℕ} (hW : 0<W) :
    ((ginibreWishartTiltMass W k n).toReal:ℂ)^(l+1)*ginibreFlatCompactNormalization (l+1) k n =
      (ginibreDenseMoment (n*(l+1)) k (W*(l+1)):ℂ) := by
  rw [ginibreWishartTiltMass_toReal_eq_denseMoment k n hW,
    ginibreFlatCompactNormalization_eq_factorialRatio l k n,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ginibreDenseMoment_eq_radial_factorialRatio n (l+1) k hW (Nat.succ_pos l)]

end NHBandPoisson
