module

public import NHBandPoisson.CrossoverBulkRetainedPrefactor
public import NHBandPoisson.CrossoverSpatialDividedNormalization
public import NHBandPoisson.CrossoverCenterRetainedPrefactor

/-! After moving the true positive measure inside the integral, the
finite Haar orbital prefactor has the same units throughout the bulk. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def crossoverBulkUnnormalizedOrbitalPrefactor (k l p : ℕ) (q : ℝ) : ℝ :=
  let W := (k+1)+p
  let N := W*(l+1)
  let K := (complexWishartDensityConstant (k+1) p)^(l+1)*
    (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  let D := ginibreTangentFourierDeterminant l q
  let m := (ginibreWishartTiltMass (W:ℝ) (k+1) p).toReal
  schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal*
    m^(l+1)*(Z.toReal*D^((k+1)*(k+1)))*(((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))⁻¹

theorem crossoverBulkUnnormalizedOrbitalPrefactor_mul_volume_eq_center
    (k l p : ℕ) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) :
    let W := (k+1)+p
    crossoverBulkUnnormalizedOrbitalPrefactor k l p q * ginibreAngularGaussianVolume (k+1) l q W =
      crossoverBulkUnnormalizedOrbitalPrefactor k l p 0 * ginibreAngularGaussianVolume (k+1) l 0 W := by
  intro W
  have hW : 0<W := by unfold W; omega
  have h := crossoverSpatialBulkFourierVolumes_cancel k l W W hW hq hδ hδ₁ hBulk
  have h₀ := crossoverSpatialBulkFourierVolumes_cancel k l W W hW (q:=0) (δ:=1)
    le_rfl zero_lt_one le_rfl (by norm_num)
  dsimp only at h h₀
  let G (q : ℝ) := ((ginibreFrameTangentFreePartition (k+1) l q W).toReal *
     ginibreAngularGaussianVolume (k+1) l q (W:ℝ))*(ginibreTangentFourierDeterminant l q)^((k+1)*(k+1))
  have hEq : G q=G 0 := h.trans h₀.symm
  unfold crossoverBulkUnnormalizedOrbitalPrefactor
  dsimp only
  convert congrArg (fun x : ℝ ↦ schurFlagReferenceVolumeFactor (W*(l+1)) (k+1) *
    ((W:ℝ)/Real.pi)^((k+1)*(W*(l+1))) *
    ((complexWishartDensityConstant (k+1) p)^(l+1)*
      (complexWishartDensityConstant (k+1) (W*(l+1)-(k+1)))⁻¹).toReal*
    (ginibreWishartTiltMass (W:ℝ) (k+1) p).toReal^(l+1)*
    ((((W*(l+1):ℕ):ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))⁻¹*x) hEq using 1 <;>
    unfold G <;> ring

theorem crossoverBulkUnnormalizedOrbitalPrefactor_mul_retainedCoefficient_eq_centerUnits
    (k l p : ℕ) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) :
    let W := (k+1)+p
    let t := crossoverBulkCompactHeatStep (W:ℝ) q
    let T := (l+1:ℝ)*t
    crossoverBulkUnnormalizedOrbitalPrefactor k l p q *
      (crossoverBulkRetainedAngularCoefficient (k+1) l q t).toReal =
      (crossoverBulkUnnormalizedOrbitalPrefactor k l p 0 * ginibreAngularGaussianVolume (k+1) l 0 W) *
        crossoverCompactTangentReturnFactor (k+1) T := by
  intro W t T
  have hq' := hBulk.trans_lt (sub_lt_self _ hδ)
  have hW : 0<(W:ℝ) := by unfold W; positivity
  have ht : t=1/((W:ℝ)*(2*(1-q)/3)) := by
    unfold t crossoverBulkCompactHeatStep
    field_simp [(sub_pos.mpr hq').ne',hW.ne']
  rw [toReal_crossoverBulkRetainedAngularCoefficient (k+1) l hq hq' hW ht,← mul_assoc]
  exact congrArg (fun x ↦ x*crossoverCompactTangentReturnFactor (k+1) T)
    (crossoverBulkUnnormalizedOrbitalPrefactor_mul_volume_eq_center k l p hq hδ hδ₁ hBulk)

set_option maxHeartbeats 6200000 in
theorem crossoverBulkUnnormalizedOrbitalPrefactor_mul_centerVolume_eq_microScale
    (k l p : ℕ) (hp : 0<p)
    (hP₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠0)
    (hP₁ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠⊤) :
    let W := (k+1)+p
    let N := W*(l+1)
    crossoverBulkUnnormalizedOrbitalPrefactor k l p 0 * ginibreAngularGaussianVolume (k+1) l 0 W =
      ginibreMicroscopicDividedScale (k+1) N := by
  intro W N
  let S := ginibreMicroscopicDividedScale (k+1) N
  let m := (ginibreFrameTrueTangentMeasure k l W 0 univ).toReal
  let c := crossoverBulkUnnormalizedOrbitalPrefactor k l p 0
  let U (v : ℝ) := ginibreAngularGaussianVolume (k+1) l 0 v
  have hW : 0<W := by unfold W; omega
  have hN : 0<N := Nat.mul_pos hW (Nat.succ_pos _)
  have hS : 0<S := ginibreMicroscopicDividedScale_pos _ hN
  have hm : 0<m := ENNReal.toReal_pos hP₀ hP₁
  have hForm : crossoverSpatialCenteredDividedPrefactor k l p=c*U p*m := by
    let K := (complexWishartDensityConstant (k+1) p)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let Z := ginibreFrameTangentFreePartition (k+1) l 0 W
    let D := ginibreTangentFourierDeterminant l 0
    have hNorm : (crossoverSpatialCenteredHaarPinNormalization k l p).toReal =
        ((W:ℝ)/Real.pi)^((k+1)*N)*(K.toReal*Z.toReal*m) := by
      unfold crossoverSpatialCenteredHaarPinNormalization
      have hN' : (l+1)*W=N := Nat.mul_comm _ _
      change (ENNReal.ofReal (((W:ℝ)/Real.pi)^((k+1)*((l+1)*W)))*
        (K*Z*ginibreFrameTrueTangentMeasure k l W 0 univ)).toReal=_
      rw [hN',ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
      simp only [ENNReal.toReal_mul,m]
    unfold crossoverSpatialCenteredDividedPrefactor
    rw [hNorm,div_eq_mul_inv,_root_.mul_inv_rev,inv_toReal_crossoverSpatialRadialPolarNormalization k l p hp]
    unfold c crossoverBulkUnnormalizedOrbitalPrefactor U K Z
    dsimp only
    ring
  have hU : 0<U p := by
    unfold U ginibreAngularGaussianVolume
    rw [re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant]
    have hD := ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1)
      zero_lt_one le_rfl (by norm_num) l
    unfold ginibreFlatCompactVolumeConstant
    positivity
  have hEq := crossoverSpatialCenteredDividedPrefactor_div_scale_mul_angularVolumeRatio k l p hp
  change (crossoverSpatialCenteredDividedPrefactor k l p/S)*(U W/U p)=m at hEq
  rw [hForm] at hEq
  have hCancel : (c*U p*m/S)*(U W/U p)=(c*U W/S)*m := by field_simp [hS.ne',hU.ne']
  rw [hCancel] at hEq
  exact (div_eq_one_iff_eq hS.ne').mp (mul_right_cancel₀ hm.ne' (hEq.trans (one_mul m).symm))

theorem crossoverBulkUnnormalizedOrbitalPrefactor_mul_retainedCoefficient_eq_microScale
    (k l p : ℕ) (hp : 0<p)
    (hP₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠0)
    (hP₁ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠⊤)
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) :
    let W := (k+1)+p
    let N := W*(l+1)
    let t := crossoverBulkCompactHeatStep (W:ℝ) q
    crossoverBulkUnnormalizedOrbitalPrefactor k l p q *
      (crossoverBulkRetainedAngularCoefficient (k+1) l q t).toReal =
      ginibreMicroscopicDividedScale (k+1) N *
        crossoverCompactTangentReturnFactor (k+1) ((l+1:ℝ)*t) := by
  intro W N t
  rw [crossoverBulkUnnormalizedOrbitalPrefactor_mul_retainedCoefficient_eq_centerUnits k l p hq hδ hδ₁ hBulk]
  exact congrArg (fun x ↦ x*crossoverCompactTangentReturnFactor (k+1) ((l+1:ℝ)*t))
    (crossoverBulkUnnormalizedOrbitalPrefactor_mul_centerVolume_eq_microScale k l p hp hP₀ hP₁)

end NHBandPoisson
