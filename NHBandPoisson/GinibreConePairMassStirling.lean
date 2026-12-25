module

public import NHBandPoisson.GinibreConePairMass
public import NHBandPoisson.GinibreWishartStirling

/-! A pair increment has the expected Gaussian-scale mass, uniformly in the width. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k : ℕ}

def ginibreConePairMass (rank w : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : HermitianMatrixCoordinates rank,
    hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure rank

def ginibreConePairLogConstant (k : ℕ) : ℝ :=
  ginibreWishartLogConstant k+(k:ℝ)^2/2*(Real.log 3-Real.log 2)

theorem log_ginibreConePairMass {w : ℕ} (hw : k<w) :
    Real.log (ginibreConePairMass k w).toReal =
      ginibreConePairLogConstant k-(k:ℝ)^2/2*Real.log w +
        (ginibreWishartLogWidthError k (w-k)+ginibreWishartLogWidthError k (2*w-k)-
          ginibreWishartLogWidthError k (3*w-k)) := by
  let P := complexWishartDensityConstant k (w-k)
  let Q := complexWishartDensityConstant k (2*w-k)
  let R := complexWishartDensityConstant k (3*w-k)
  have h (n : ℕ) : 0<(complexWishartDensityConstant k n).toReal :=
    ENNReal.toReal_pos (complexWishartDensityConstant_ne_zero _ _)
      (complexWishartDensityConstant_ne_top _ _)
  have hP : 0<(P⁻¹).toReal := by rw [ENNReal.toReal_inv]; exact inv_pos.mpr (h _)
  have hQ : 0<(Q⁻¹).toReal := by rw [ENNReal.toReal_inv]; exact inv_pos.mpr (h _)
  have hR : 0<(R⁻¹).toReal := by rw [ENNReal.toReal_inv]; exact inv_pos.mpr (h _)
  have hRP : R.toReal=((R⁻¹).toReal)⁻¹ := by rw [ENNReal.toReal_inv,inv_inv]
  have hS : 0<ginibreConePairScale k w := by unfold ginibreConePairScale; positivity
  have hp : 0<w-k := Nat.sub_pos_of_lt hw
  have hq : 0<2*w-k := by omega
  have hr : 0<3*w-k := by omega
  have hp' : k+(w-k)=w := by omega
  have hq' : k+(2*w-k)=2*w := by omega
  have hr' : k+(3*w-k)=3*w := by omega
  have hpLog := log_complexWishartDensityConstant_inv (k:=k) hp
  have hqLog := log_complexWishartDensityConstant_inv (k:=k) hq
  have hrLog := log_complexWishartDensityConstant_inv (k:=k) hr
  rw [hp'] at hpLog
  rw [hq'] at hqLog
  rw [hr'] at hrLog
  unfold ginibreConePairMass
  rw [lintegral_hermitianConePairWeight_one_eq_wishartRatio w hw.le]
  change Real.log (ENNReal.ofReal (ginibreConePairScale k w)*(P⁻¹*Q⁻¹*R)).toReal=_
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hS.le]
  rw [hRP,Real.log_mul hS.ne' (mul_pos (mul_pos hP hQ) (inv_pos.mpr hR)).ne',
    Real.log_mul (mul_pos hP hQ).ne' (inv_pos.mpr hR).ne',Real.log_mul hP.ne' hQ.ne',
    Real.log_inv,show P=complexWishartDensityConstant k (w-k) from rfl,
    show Q=complexWishartDensityConstant k (2*w-k) from rfl,
    show R=complexWishartDensityConstant k (3*w-k) from rfl,hpLog,hqLog,hrLog]
  have hw₀ : (0:ℝ)<w := by exact_mod_cast (Nat.zero_le k).trans_lt hw
  unfold ginibreConePairLogConstant ginibreConePairScale
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hw₀.ne',
    Real.log_mul (by norm_num : (3:ℝ)≠0) hw₀.ne']
  ring

theorem ginibreConePairMass_le_gaussian_scale {w : ℕ} (hw : k<w) (hkw : 2*k≤w) :
    ginibreConePairMass k w ≤ ENNReal.ofReal (Real.exp
      (ginibreConePairLogConstant k+15*(k:ℝ)*((k:ℝ)^2+1)) * (w:ℝ)^(-((k:ℝ)^2/2))) := by
  have hp : 0<w-k := by omega
  have hq : 0<2*w-k := by omega
  have hr : 0<3*w-k := by omega
  have hp' : k+(w-k)=w := by omega
  have hq' : k+(2*w-k)=2*w := by omega
  have hr' : k+(3*w-k)=3*w := by omega
  have hE := abs_ginibreWishartLogWidthError_le hp (show k≤w-k by omega)
  have hE' := abs_ginibreWishartLogWidthError_le hq (show k≤2*w-k by omega)
  have hE'' := abs_ginibreWishartLogWidthError_le hr (show k≤3*w-k by omega)
  rw [hp'] at hE
  rw [hq'] at hE'
  rw [hr'] at hE''
  let D := 5*(k:ℝ)*((k:ℝ)^2+1)
  have hBD : ∀ m : ℕ, 1≤m → D/(m:ℝ)≤D := fun m hm ↦
    div_le_self (by positivity) (by exact_mod_cast hm)
  have hUpper := add_le_add ((le_abs_self _).trans (hE.trans (hBD _ (by omega))))
    ((le_abs_self _).trans (hE'.trans (hBD _ (by omega))))
  have hLower := (neg_abs_le _).trans' (neg_le_neg (hE''.trans (hBD _ (by omega))))
  have hN : ginibreConePairMass k w ≠ ⊤ := by
    unfold ginibreConePairMass
    rw [lintegral_hermitianConePairWeight_one_eq_wishartRatio w hw.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        ((ENNReal.inv_ne_top).mpr (complexWishartDensityConstant_ne_zero _ _))
        ((ENNReal.inv_ne_top).mpr (complexWishartDensityConstant_ne_zero _ _)))
        (complexWishartDensityConstant_ne_top _ _))
  have hPos : 0<(ginibreConePairMass k w).toReal := by
    apply ENNReal.toReal_pos _ hN
    unfold ginibreConePairMass
    rw [lintegral_hermitianConePairWeight_one_eq_wishartRatio w hw.le]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by unfold ginibreConePairScale; positivity)).ne'
      (mul_ne_zero (mul_ne_zero
        ((ENNReal.inv_ne_zero).mpr (complexWishartDensityConstant_ne_top _ _))
        ((ENNReal.inv_ne_zero).mpr (complexWishartDensityConstant_ne_top _ _)))
        (complexWishartDensityConstant_ne_zero _ _))
  rw [← ENNReal.ofReal_toReal hN]
  apply ENNReal.ofReal_le_ofReal
  have hw₀ : (0:ℝ)<w := by exact_mod_cast (Nat.zero_le k).trans_lt hw
  rw [Real.rpow_def_of_pos hw₀,← Real.exp_add,← Real.exp_log hPos,Real.exp_le_exp,
    log_ginibreConePairMass hw]
  dsimp only [D] at hUpper hLower
  linarith only [hUpper,hLower]

end NHBandPoisson
