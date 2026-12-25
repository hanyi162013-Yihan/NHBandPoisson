module

public import NHBandPoisson.CrossoverSpatialNormalizedHaarPinTransport
public import NHBandPoisson.CrossoverSpatialRadialPolarTransport
public import NHBandPoisson.CrossoverSpatialAngularTangentNormalization
public import NHBandPoisson.GinibreMicroscopicDividedUnits

/-! The finite centered Haar, strict, radial and determinant factors
reduce to the divided spectral normalization and three scalar ratios. -/

@[expose] public noncomputable section

open Matrix Module Set
open scoped ENNReal

namespace NHBandPoisson

theorem ginibreScaledWishartDensityConstant_toReal_div_eq_tiltMass
    (r p : ℕ) {W : ℝ} (hW : 0 < W) :
    (ginibreScaledWishartDensityConstant W r 0).toReal /
      (ginibreScaledWishartDensityConstant W r p).toReal = (ginibreWishartTiltMass W r p).toReal := by
  let t := (complexWishartDeterminantTiltMass r p).toReal
  let c := (complexWishartSquareDensityConstant r).toReal
  have ht : 0 < t := ENNReal.toReal_pos (complexWishartDeterminantTiltMass_ne_zero _ _)
    (complexWishartDeterminantTiltMass_ne_top _ _)
  have hc : 0 < c := ENNReal.toReal_pos (complexWishartSquareDensityConstant_ne_zero _)
    (complexWishartSquareDensityConstant_ne_top _)
  have h0 : complexWishartDeterminantTiltMass r 0 = 1 := by
    unfold complexWishartDeterminantTiltMass
    apply Finset.prod_eq_one
    intro i _
    rw [add_zero,ENNReal.div_self (by exact_mod_cast Nat.factorial_ne_zero i) (ENNReal.natCast_ne_top _)]
  unfold ginibreScaledWishartDensityConstant complexWishartDensityConstant ginibreWishartTiltMass
  simp only [h0,div_one,ENNReal.toReal_mul,ENNReal.toReal_div,mul_zero,add_zero,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ W^(finrank ℝ (HermitianMatrixCoordinates r))),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ W^(finrank ℝ (HermitianMatrixCoordinates r)+r*p)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ W⁻¹^(r*p))]
  rw [pow_add,inv_pow]
  change (c * W^_) / (c/t*(W^_ * W^(r*p))) = (W^(r*p))⁻¹*t
  field_simp [hc.ne',ht.ne',hW.ne']

theorem inv_toReal_crossoverSpatialRadialPolarNormalization (k l p : ℕ) (hp : 0 < p) :
    let W := (k+1)+p
    (crossoverSpatialRadialPolarNormalization k l W).toReal⁻¹ =
      (ginibreWishartTiltMass (W:ℝ) (k+1) p).toReal^(l+1) *
      ginibreAngularGaussianVolume (k+1) l 0 (p:ℝ) := by
  intro W
  have hW : 0 < W := by unfold W; omega
  have hWp : W-(k+1)=p := by unfold W; omega
  unfold crossoverSpatialRadialPolarNormalization
  rw [hWp,crossoverCompactAngularTangentVolume_eq_ofReal_gaussianVolume k l p hp]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow]
  have hV : 0 < ginibreAngularGaussianVolume (k+1) l 0 (p:ℝ) := by
    have h := (crossoverCompactAngularTangentVolume_ne_zero_ne_top k l p hp).1
    rw [crossoverCompactAngularTangentVolume_eq_ofReal_gaussianVolume k l p hp] at h
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)
  rw [ENNReal.toReal_ofReal hV.le]
  let a := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) p).toReal
  let b := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) 0).toReal
  let V := ginibreAngularGaussianVolume (k+1) l 0 (p:ℝ)
  change (a^(l+1)*V⁻¹*(b^(l+1))⁻¹)⁻¹ = _
  have ht : b/a = (ginibreWishartTiltMass (W:ℝ) (k+1) p).toReal :=
    ginibreScaledWishartDensityConstant_toReal_div_eq_tiltMass _ _ (Nat.cast_pos.mpr hW)
  simp only [_root_.mul_inv_rev,inv_inv]
  rw [← ht,div_pow,div_eq_mul_inv]
  change b^(l+1)*(V*(a^(l+1))⁻¹) = (b^(l+1)*(a^(l+1))⁻¹)*V
  ac_rfl

set_option maxHeartbeats 6000000 in
theorem crossoverSpatialBulkFourierVolumes_cancel (k l W p : ℕ) (hW : 0<W)
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) :
    let D := ginibreTangentFourierDeterminant l q
    (ginibreFrameTangentFreePartition (k+1) l q W).toReal *
      ginibreAngularGaussianVolume (k+1) l q (p:ℝ)*D^((k+1)*(k+1)) =
      ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W *
        ginibreFlatCompactGaussianPrefactor p (l+1) (k+1) := by
  intro D
  have hD : 0 < D := ginibreTangentFourierDeterminant_pos hq hδ hδ₁ hBulk l
  let d := (k+1)*(k+1)
  let f := (Real.sqrt D)⁻¹^d
  let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W
  let A := ginibreFlatCompactGaussianPrefactor p (l+1) (k+1)
  have hf : 0 ≤ f := by unfold f; positivity
  have hG : 0 < G := ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW
  have hZ : (ginibreFrameTangentFreePartition (k+1) l q W).toReal = G*f := by
    have h := ginibreFrameTangentFreePartition_eq_fourierNormalization (k+1) l W
      hq hδ hδ₁ hBulk hW
    change _ = ENNReal.ofReal (G*f) at h
    rw [h,ENNReal.toReal_ofReal (mul_nonneg hG.le hf)]
  have hA : ginibreAngularGaussianVolume (k+1) l q (p:ℝ) = A*f := by
    unfold ginibreAngularGaussianVolume
    rw [re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant]
    have hPow : D^(-((((k+1:ℕ):ℝ)^2)/2):ℝ)=f := by
      have he : (((k+1:ℕ):ℝ)^2)/2=(1/2:ℝ)*(d:ℝ) := by unfold d; push_cast; ring
      rw [he,Real.rpow_neg hD.le,Real.rpow_mul hD.le (1/2) (d:ℝ),
        Real.rpow_natCast,← Real.sqrt_eq_rpow,← inv_pow]
    let s : ℝ := (((k+1:ℕ):ℝ)^2)/2
    let b := ((l+1:ℕ):ℝ)^s *
      (ginibreFlatCompactVolumeConstant (k+1)*(2*Real.pi/(p:ℝ))^s)^l
    change D^(-s)*((l+1:ℕ):ℝ)^s *
      (ginibreFlatCompactVolumeConstant (k+1)*(2*Real.pi/(p:ℝ))^s)^l = A*f
    have hb : b = A := by unfold b A ginibreFlatCompactGaussianPrefactor; rw [Nat.add_sub_cancel]
    rw [mul_assoc]
    change D^(-s)*b = A*f
    rw [show D^(-s)=f from hPow,hb,mul_comm]
  have hCancel : f*f*D^d = 1 := by
    unfold f
    rw [← mul_pow,← mul_pow,← pow_two,inv_pow,Real.sq_sqrt hD.le,
      inv_mul_cancel₀ hD.ne',one_pow]
  rw [hZ,hA]
  change (G*f)*(A*f)*D^d = G*A
  rw [show (G*f)*(A*f)*D^d = (G*A)*(f*f*D^d) by ring, hCancel, mul_one]

set_option maxHeartbeats 6000000 in
theorem crossoverSpatialCenteredFourierVolumes_cancel (k l p : ℕ) (hp : 0 < p) :
    let W := (k+1)+p
    let D := ginibreTangentFourierDeterminant l 0
    (ginibreFrameTangentFreePartition (k+1) l 0 W).toReal *
      ginibreAngularGaussianVolume (k+1) l 0 (p:ℝ)*D^((k+1)*(k+1)) =
      ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W *
        ginibreFlatCompactGaussianPrefactor p (l+1) (k+1) := by
  intro W D
  exact crossoverSpatialBulkFourierVolumes_cancel k l W p (by unfold W; omega)
    (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl (by norm_num)

def crossoverSpatialCenteredDividedPrefactor (k l p : ℕ) : ℝ :=
  let W := (k+1)+p
  let N := W*(l+1)
  let D := ginibreTangentFourierDeterminant l 0
  schurFlagReferenceVolumeFactor N (k+1) *
    (crossoverSpatialCenteredHaarPinNormalization k l p).toReal *
    D^((k+1)*(k+1)) /
    ((crossoverSpatialRadialPolarNormalization k l W).toReal *
      (((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1))))

set_option maxHeartbeats 10000000 in
theorem crossoverSpatialCenteredDividedPrefactor_eq_calibrated (k l p : ℕ) (hp : 0 < p) :
    let W := (k+1)+p
    let N := W*(l+1)
    let T := ginibreFlatPositiveFramePartition (k:=k+1) (n:=l) W
    let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W
    let U := (ginibreFlatCompactNormalization (l+1) (k+1) p).re
    let A := ginibreFlatCompactGaussianPrefactor p (l+1) (k+1)
    let P := ginibreFrameTrueTangentMeasure k l W 0 univ
    crossoverSpatialCenteredDividedPrefactor k l p =
      ginibreMicroscopicDividedScale (k+1) N *
        ((G/T.toReal)*(ginibreDenseMoment (p*(l+1)) (k+1) N/ginibreDenseMoment (N-(k+1)) (k+1) N)) *
        (A/U)*P.toReal := by
  intro W N T G U A P
  let K := ((complexWishartDensityConstant (k+1) p)^(l+1)*
    (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹)
  let M := (ginibreWishartTiltMass (W:ℝ) (k+1) p).toReal
  let Z := ginibreFrameTangentFreePartition (k+1) l 0 W
  let Z₀ := ginibreAngularGaussianVolume (k+1) l 0 (p:ℝ)
  let D := ginibreTangentFourierDeterminant l 0
  let C := (((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))
  have hW : 0 < W := by unfold W; omega
  have hu : 0 < U := by
    obtain ⟨e,_,he⟩ := exists_ginibreFlatCompactNormalization_error p l (k+1) hp
    have hre : U = A * Real.exp e := congrArg Complex.re he
    rw [hre]
    unfold A ginibreFlatCompactGaussianPrefactor ginibreFlatCompactVolumeConstant
    positivity
  have hNorm : (crossoverSpatialCenteredHaarPinNormalization k l p).toReal =
      ((W:ℝ)/Real.pi)^((k+1)*N)*(K.toReal*Z.toReal*P.toReal) := by
    unfold crossoverSpatialCenteredHaarPinNormalization
    have hN : (l+1)*W=N := Nat.mul_comm _ _
    change (ENNReal.ofReal (((W:ℝ)/Real.pi)^((k+1)*((l+1)*W)))*(K*Z*P)).toReal = _
    rw [hN,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_mul]
  unfold crossoverSpatialCenteredDividedPrefactor
  rw [hNorm,div_eq_mul_inv,_root_.mul_inv_rev,inv_toReal_crossoverSpatialRadialPolarNormalization k l p hp]
  change schurFlagReferenceVolumeFactor N (k+1) * (((W:ℝ)/Real.pi)^((k+1)*N) *
    (K.toReal*Z.toReal*P.toReal))*D^((k+1)*(k+1))*(C⁻¹*(M^(l+1)*Z₀)) = _
  have hCancel : Z.toReal*Z₀*D^((k+1)*(k+1)) = G*A := crossoverSpatialCenteredFourierVolumes_cancel k l p hp
  have hUnits := ginibreMicroscopicDividedScale_eq_retained_units (k+1) l p hW
  change schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal*G*(M^(l+1)*U)/C =
    ginibreMicroscopicDividedScale (k+1) N *
      ((G/T.toReal)*(ginibreDenseMoment (p*(l+1)) (k+1) N/ginibreDenseMoment (N-(k+1)) (k+1) N)) at hUnits
  rw [← hUnits]
  calc
    _ = schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal*
      (Z.toReal*Z₀*D^((k+1)*(k+1)))*M^(l+1)*C⁻¹*P.toReal := by ring
    _ = _ := by rw [hCancel]; field_simp [hu.ne']

end NHBandPoisson
