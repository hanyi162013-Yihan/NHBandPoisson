module

public import NHBandPoisson.GinibreCompactDenseUnits
public import NHBandPoisson.GinibreDenseCoareaConstant
public import NHBandPoisson.GinibreFlatPositiveFrameStirling

/-! The scale of the original divided density agrees with the dense
Ginibre scale, up to the flat cone and radial calibration factors. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace NHBandPoisson

def ginibreMicroscopicDividedScale (k N : ℕ) : ℝ :=
  (N:ℝ)^(k+ginibreTriangularDimension k)/(Real.pi^k*∏ j : Fin k,(j.val.factorial:ℝ))

theorem ginibreMicroscopicDividedScale_pos (k : ℕ) {N : ℕ} (hN : 0<N) :
    0<ginibreMicroscopicDividedScale k N := by
  unfold ginibreMicroscopicDividedScale
  positivity

set_option maxHeartbeats 4400000 in
theorem ginibreFlatPositiveFramePartition_toReal_mul_wishartRatio
    (k l n : ℕ) :
    let W := k+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant k n)^(l+1)*
      (complexWishartDensityConstant k (N-k))⁻¹
    (ginibreFlatPositiveFramePartition (k:=k) (n:=l) W).toReal*K.toReal=(l+1:ℝ)^(k*N) := by
  intro W N K
  let B := (complexWishartDensityConstant k n).toReal
  let C := (complexWishartDensityConstant k (N-k)).toReal
  have hB : 0<B := ENNReal.toReal_pos (complexWishartDensityConstant_ne_zero _ _)
    (complexWishartDensityConstant_ne_top _ _)
  have hC : 0<C := ENNReal.toReal_pos (complexWishartDensityConstant_ne_zero _ _)
    (complexWishartDensityConstant_ne_top _ _)
  rw [show (ginibreFlatPositiveFramePartition (k:=k) (n:=l) W).toReal=
      (l+1:ℝ)^(k*N)*B⁻¹^(l+1)*C by
    unfold W
    rw [ginibreFlatPositiveFramePartition_eq_wishartRatio]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,
      B,C,N,W]
    rw [ENNReal.toReal_ofReal (by positivity)]]
  rw [show K.toReal=B^(l+1)*C⁻¹ by
    unfold K B C
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv]]
  calc
    _ = (l+1:ℝ)^(k*N)*(B⁻¹^(l+1)*B^(l+1))*(C*C⁻¹) := by ring
    _ = _ := by rw [← mul_pow,inv_mul_cancel₀ hB.ne',mul_inv_cancel₀ hC.ne',one_pow,mul_one,mul_one]

set_option maxHeartbeats 6500000 in
theorem ginibreMicroscopicDividedScale_eq_retained_units
    (k l n : ℕ) (hW : 0<k+n) :
    let W := k+n
    let N := W*(l+1)
    let T := ginibreFlatPositiveFramePartition (k:=k) (n:=l) W
    let G := ginibreFlatPositiveFrameGaussianVolume k (l+1) W
    let U := (ginibreFlatCompactNormalization (l+1) k n).re
    let M := (ginibreWishartTiltMass (W:ℝ) k n).toReal
    let K := (complexWishartDensityConstant k n)^(l+1)*
      (complexWishartDensityConstant k (N-k))⁻¹
    let c := ((N:ℝ)/Real.pi)^(Fintype.card (FlagLowerEntry k))
    let calibration := (G/T.toReal)*(ginibreDenseMoment (n*(l+1)) k N/ginibreDenseMoment (N-k) k N)
    schurFlagReferenceVolumeFactor N k*((W:ℝ)/Real.pi)^(k*N)*K.toReal*G*(M^(l+1)*U)/c=
      ginibreMicroscopicDividedScale k N*calibration := by
  intro W N T G U M K c calibration
  have hN : 0<N := Nat.mul_pos hW (Nat.succ_pos l)
  have hNk : k≤N := (Nat.le_add_right k n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hK := ginibreFlatPositiveFramePartition_toReal_mul_wishartRatio k l n
  dsimp only at hK
  change T.toReal*K.toReal=(l+1:ℝ)^(k*N) at hK
  have hL : 0<(l+1:ℝ) := by positivity
  have hT : T.toReal≠0 := by
    intro h
    rw [h,zero_mul] at hK
    exact (pow_pos hL _).ne' hK.symm
  have hK' : K.toReal=(l+1:ℝ)^(k*N)/T.toReal := (eq_div_iff hT).mpr
    ((mul_comm _ _).trans hK)
  have hM : M^(l+1)*U=ginibreDenseMoment (n*(l+1)) k N := by
    have h := congrArg Complex.re (ginibreOrdinaryCompact_denseUnits n l k hW)
    rw [show ginibreFlatCompactNormalization (l+1) k n=(U:ℂ) by
      rw [ginibreFlatCompactNormalization_eq_factorialRatio]
      simp only [U,ginibreFlatCompactNormalization_eq_factorialRatio,Complex.ofReal_re],
      ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re] at h
    exact h
  have hC : c⁻¹=(Real.pi/(N:ℝ))^(ginibreTriangularDimension k) := by
    unfold c
    rw [card_ginibreFlagLowerEntry,← inv_pow,inv_div]
  have hDense := ginibreDenseCoareaConstant k (N-k) (by rwa [Nat.add_sub_of_le hNk])
  dsimp only at hDense
  rw [Nat.add_sub_of_le hNk] at hDense
  have hDense' : schurFlagReferenceVolumeFactor N k*((N:ℝ)/Real.pi)^(k*N)*c⁻¹=
      ginibreMicroscopicDividedScale k N/ginibreDenseMoment (N-k) k N := by
    apply (eq_div_iff (ginibreDenseMoment_pos _ _ hN).ne').mpr
    rw [hC]
    unfold ginibreMicroscopicDividedScale
    convert hDense using 1 <;> ring
  rw [hK',hM,div_eq_mul_inv]
  have hPow : ((W:ℝ)/Real.pi)^(k*N)*(l+1:ℝ)^(k*N)=((N:ℝ)/Real.pi)^(k*N) := by
    rw [← mul_pow]
    congr 1
    unfold N
    push_cast
    ring
  calc
    _ = (schurFlagReferenceVolumeFactor N k*
        (((W:ℝ)/Real.pi)^(k*N)*(l+1:ℝ)^(k*N))*c⁻¹)*
          ((G/T.toReal)*ginibreDenseMoment (n*(l+1)) k N) := by ring
    _ = _ := by rw [hPow,hDense']; unfold calibration; ring

end NHBandPoisson
