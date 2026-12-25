module

public import NHBandPoisson.GinibreRowConstraintDeterminant

/-! The determinant ratio between weighted and additive closure is
bounded by the inverse squared determinant of the mean weight. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Kronecker

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def ginibreRowConstraintDensityRatio (K : Matrix J J ℂ) (E : J → Matrix I I ℂ) : ℝ :=
  ((∑ i, ∑ j, K i j).re)^(Fintype.card I) /
    (gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ))
      (ginibreRowConstraintMatrix E)).det.re

omit [DecidableEq J] in
theorem ginibreRowConstraintCovariance_additive (K : Matrix J J ℂ) :
    gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ))
      (ginibreRowConstraintMatrix (fun _ : J ↦ (1:Matrix I I ℂ))) =
      (∑ i, ∑ j, K i j) • (1:Matrix I I ℂ) := by
  simp only [ginibreRowConstraintCovariance_eq_sum,Matrix.conjTranspose_one,Matrix.one_mul,
    Finset.sum_smul]

omit [DecidableEq J] in
private theorem sum_entries_re_nonneg {K : Matrix J J ℂ} (hK : K.PosSemidef) :
    0≤(∑ i, ∑ j, K i j).re := by
  have h := hK.dotProduct_mulVec_nonneg (fun _ : J ↦ (1:ℂ))
  apply (Complex.nonneg_iff.mp ?_).1
  simpa only [Matrix.mulVec,dotProduct,Pi.star_apply,star_one,mul_one,one_mul] using h

theorem ginibreRowConstraintDensityRatio_le [Nonempty J]
    {K : Matrix J J ℂ} (hK : K.PosDef) (E : J → Matrix I I ℂ) {a b : ℝ}
    (ha : 0<a) (hb : 0≤b)
    (hLo : (K-(a:ℂ) • 1).PosSemidef) (hHi : ((b:ℂ) • 1-K).PosSemidef)
    (hE : IsUnit (∑ i, E i)) :
    let M := ((Fintype.card J:ℂ)⁻¹) • (∑ i, E i)
    ginibreRowConstraintDensityRatio K E≤
      (b/a)^(Fintype.card I)*(‖M.det‖^2)⁻¹ := by
  intro M
  let L := (Fintype.card J:ℝ)
  let Q := gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ))
    (ginibreRowConstraintMatrix E)
  let s := (∑ i, ∑ j, K i j).re
  let d := Fintype.card I
  have hL : 0<L := by unfold L; exact_mod_cast Fintype.card_pos
  have hS : 0≤s := sum_entries_re_nonneg hK.posSemidef
  have hTop := sum_entries_re_nonneg hHi
  have hSq : s≤b*L := by
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum] at hTop
    have he : (∑ i, ∑ j, (1:Matrix J J ℂ) i j)=(Fintype.card J:ℂ) := by
      simp [Matrix.one_apply]
    rw [he,Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re] at hTop
    exact sub_nonneg.mp hTop
  have hD : (a*L)^d*‖M.det‖^2≤Q.det.re :=
    ginibreRowConstraintCovariance_det_lower K E ha hLo hE
  have hMd : M.det≠0 := by
    change ((((Fintype.card J:ℂ)⁻¹) • (∑ i, E i)).det)≠0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)))
      ((Matrix.isUnit_iff_isUnit_det _).mp hE).ne_zero
  have hQ : 0<(a*L)^d*‖M.det‖^2 := mul_pos (pow_pos (mul_pos ha hL) _)
    (pow_pos (norm_pos_iff.mpr hMd) _)
  unfold ginibreRowConstraintDensityRatio
  change s^d/Q.det.re≤_
  calc
    _ ≤ (b*L)^d/((a*L)^d*‖M.det‖^2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hS hSq _) hQ hD
    _ = _ := by
      rw [← div_div,← div_pow,mul_div_mul_right _ _ hL.ne',div_eq_mul_inv]

end NHBandPoisson
