module

public import NHBandPoisson.JointProjectiveSpectralWeight
public import NHBandPoisson.GammaAdjugateMark

/-! The normalized mark depends on the support-weighted profile mass
and the scalar overlap of the two lines. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {n W ℓ : ℕ}

noncomputable def jointActiveLineMass (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (l r : Fin (n+1) → ℂ) : ℝ :=
  ∑ p : JointSupportedEntry S, ‖l p.val.1‖^2*‖r p.val.2‖^2

noncomputable def jointProjectiveLineMark (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (l r : Fin (n+1) → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (jointActiveLineMass S l r/(3*(W:ℝ)*‖∑ j,l j*r j‖^2))

theorem continuous_jointActiveLineMass (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S] :
    Continuous (fun p : (Fin (n+1) → ℂ) × (Fin (n+1) → ℂ) ↦ jointActiveLineMass S p.1 p.2) := by
  classical
  unfold jointActiveLineMass
  fun_prop

theorem measurable_jointProjectiveLineMark (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S] :
    Measurable (fun p : (Fin (n+1) → ℂ) × (Fin (n+1) → ℂ) ↦ jointProjectiveLineMark W S p.1 p.2) := by
  unfold jointProjectiveLineMark
  exact ENNReal.measurable_ofReal.comp (continuous_jointActiveLineMass S |>.measurable.div (by fun_prop))

theorem jointActiveLineMass_nonneg (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (l r : Fin (n+1) → ℂ) : 0≤jointActiveLineMass S l r := by
  unfold jointActiveLineMass
  positivity

theorem jointActiveLineMass_pos_of (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (l r : Fin (n+1) → ℂ) (p : JointSupportedEntry S) (hl : l p.val.1≠0) (hr : r p.val.2≠0) :
    0<jointActiveLineMass S l r := by
  classical
  unfold jointActiveLineMass
  have hP : 0<‖l p.val.1‖^2*‖r p.val.2‖^2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hl)) (sq_pos_of_pos (norm_pos_iff.mpr hr))
  exact hP.trans_le (Finset.single_le_sum (f := fun p : JointSupportedEntry S ↦ ‖l p.val.1‖^2*‖r p.val.2‖^2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ p))

theorem jointActiveLineMass_smul (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (a b : ℂ) (l r : Fin (n+1) → ℂ) :
    jointActiveLineMass S (a • l) (b • r)=‖a‖^2*‖b‖^2*jointActiveLineMass S l r := by
  unfold jointActiveLineMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  ring

theorem jointProjectiveLineMark_smul (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    {a b : ℂ} (ha : a≠0) (hb : b≠0) (l r : Fin (n+1) → ℂ) :
    jointProjectiveLineMark W S (a • l) (b • r)=jointProjectiveLineMark W S l r := by
  have hsum : (∑ j, (a • l) j*(b • r) j)=(a*b)*(∑ j,l j*r j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  unfold jointProjectiveLineMark
  rw [jointActiveLineMass_smul,hsum,norm_mul,norm_mul,mul_pow,mul_pow]
  congr 1
  rw [show 3*(W:ℝ)*(‖a‖^2*‖b‖^2*‖∑ j,l j*r j‖^2)=
    (‖a‖^2*‖b‖^2)*(3*(W:ℝ)*‖∑ j,l j*r j‖^2) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hb)))]

theorem jointProjectiveLineMark_normalized (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (l r : Fin (n+1) → ℂ) (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1) :
    jointProjectiveLineMark W S (normalizedGaussianDirection l) (normalizedGaussianDirection r)=
      jointProjectiveLineMark W S l r := by
  unfold normalizedGaussianDirection
  exact jointProjectiveLineMark_smul W S
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (directionLengthSq_pos_of_pin l hl)).ne'))
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (directionLengthSq_pos_of_pin r hr)).ne')) l r

theorem jointProjectiveLineMark_inv_eq (W : ℕ) (hW : 0<W) (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (l r : Fin (n+1) → ℂ) (hS : 0<jointActiveLineMass S l r) (hO : (∑ j,l j*r j)≠0) :
    (jointProjectiveLineMark W S l r)⁻¹=
      ENNReal.ofReal (3*(W:ℝ)*‖∑ j,l j*r j‖^2/jointActiveLineMass S l r) := by
  have h : 0<3*(W:ℝ)*‖∑ j,l j*r j‖^2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hO))
  rw [jointProjectiveLineMark,← ENNReal.ofReal_inv_of_pos (div_pos hS h),inv_div]

noncomputable def jointSupportedAdjugateMass (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : ℝ :=
  ∑ p : JointSupportedEntry S, ‖Y.adjugate p.val.2 p.val.1‖^2

theorem jointSupportedAdjugateMass_eq_pinned (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (l r : Fin (n+1) → ℂ)
    (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1) (hL : l ᵥ*Y=0) (hR : Y*ᵥr=0) :
    jointSupportedAdjugateMass S Y=jointActiveLineMass S l r*
      ‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖^2 := by
  unfold jointSupportedAdjugateMass jointActiveLineMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [jointAdjugate_apply_eq_pinned_lines Y l r (Fin.last n) hl hr hL hR p.val.2 p.val.1,
    adjugate_diag_last_eq_castSuccMinor,norm_mul,norm_mul,mul_pow,mul_pow,mul_comm (‖r p.val.2‖^2)]

theorem jointProjectiveLineMark_eq_adjugateMass (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (l r : Fin (n+1) → ℂ) (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1)
    (hL : l ᵥ*Y=0) (hR : Y*ᵥr=0) (hM : (Y.submatrix Fin.castSucc Fin.castSucc).det≠0) :
    ENNReal.ofReal ((jointSupportedAdjugateMass S Y/(3*(W:ℝ)))/‖Y.charpoly.coeff 1‖^2)=
      jointProjectiveLineMark W S (normalizedGaussianDirection l) (normalizedGaussianDirection r) := by
  rw [jointProjectiveLineMark_normalized W S l r hl hr,jointProjectiveLineMark,
    jointSupportedAdjugateMass_eq_pinned S Y l r hl hr hL hR,
    norm_charpoly_coeff_one_eq_pinnedOverlap_mul_minor Y l r hl hr hL hR,mul_pow]
  congr 1
  let d := ‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖^2
  have hd : d≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hM)
  change (jointActiveLineMass S l r*d/(3*(W:ℝ)))/(‖∑ j,l j*r j‖^2*d)=_
  rw [div_div,← mul_assoc (3*(W:ℝ)),mul_div_mul_right _ _ hd]

end NHBandPoisson
