module

public import NHBandPoisson.CrossoverBulkOrbitalPrefactor

/-! The signed contour-sector estimates have the normalization of the
microscopic divided density in the original finite coarea. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3400000 in
theorem enorm_crossoverBulkContourCoareaFactor_mul_volumes (k l p : ℕ) (hp : 0<p)
    (hP₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠0)
    (hP₁ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠⊤)
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) :
    let W := k+1+p
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) p)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let c : ℝ := schurFlagReferenceVolumeFactor N (k+1)*(((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
      Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
    let S := (ginibreWishartTiltMass (W:ℝ) (k+1) p)^(l+1)*
      ENNReal.ofReal (Real.exp ((W:ℝ)*(k+1:ℝ)*q*(l+1:ℝ)))
    let Z := ginibreFrameTangentFreePartition (k+1) l q W
    let Ω := ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) l q W)
    let Δ := (ginibreTangentFourierDeterminant l q : ℂ)^Fintype.card (Fin (k+1)×Fin (k+1))
    ‖(c:ℂ)*Δ/(ginibreMicroscopicDividedScale (k+1) N:ℂ)‖ₑ*(S*Z*Ω) =
      ENNReal.ofReal ((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)) := by
  intro W N K c S Z Ω Δ
  have hW : 0<W := by unfold W; omega
  have hWr : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hNr : 0<(N:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hW (Nat.succ_pos l))
  have hm := ginibreMicroscopicDividedScale_pos (k+1) (Nat.mul_pos hW (Nat.succ_pos l))
  have hFourier := ginibreTangentFourierDeterminant_pos hq hδ hδ₁ hBulk l
  have hZ : Z≠⊤ := by
    unfold Z
    rw [ginibreFrameTangentFreePartition_eq_fourierNormalization (k+1) l W hq hδ hδ₁ hBulk hW]
    exact ENNReal.ofReal_ne_top
  have hT : ginibreWishartTiltMass (W:ℝ) (k+1) p≠⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top _ _)
  let D := (ginibreTangentFourierDeterminant l q)^((k+1)*(k+1))
  let U := ginibreAngularGaussianVolume (k+1) l q W
  let b := ((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1))
  let T := (ginibreWishartTiltMass (W:ℝ) (k+1) p).toReal^(l+1)
  let x := (W:ℝ)*(k+1:ℝ)*q*(l+1:ℝ)
  let m := ginibreMicroscopicDividedScale (k+1) N
  have hC : 0≤c := by unfold c schurFlagReferenceVolumeFactor; positivity
  have hD : 0≤D := by unfold D; positivity
  have hU : 0≤U := by
    unfold U ginibreAngularGaussianVolume ginibreFlatCompactVolumeConstant
    rw [re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant]
    positivity
  have hDel : Δ=(D:ℂ) := by
    unfold Δ D
    simp only [Complex.ofReal_pow,Fintype.card_prod,Fintype.card_fin]
  have hS : S=ENNReal.ofReal (T*Real.exp x) := by
    unfold S T x
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hT]
  have hV := (crossoverBulkUnnormalizedOrbitalPrefactor_mul_volume_eq_center k l p hq hδ hδ₁ hBulk).trans
    (crossoverBulkUnnormalizedOrbitalPrefactor_mul_centerVolume_eq_microScale k l p hp hP₀ hP₁)
  change crossoverBulkUnnormalizedOrbitalPrefactor k l p q*U=m at hV
  have hV' : c*D*(T*Real.exp x)*Z.toReal*U=m*b := by
    have hb : 0<b := by unfold b; positivity
    have hC' : c*Real.exp x =
        schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal := by
      have hx : -(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ) = -x := by unfold x; ring
      unfold c
      rw [hx,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
      ring
    have hForm : crossoverBulkUnnormalizedOrbitalPrefactor k l p q=c*Real.exp x*T*(Z.toReal*D)*b⁻¹ := by
      rw [hC']
      rfl
    rw [hForm] at hV
    calc
      _ = (c*Real.exp x*T*(Z.toReal*D)*b⁻¹*U)*b := by field_simp [hb.ne'] <;> ring
      _ = _ := by rw [hV]
  rw [hDel,← Complex.ofReal_mul,← Complex.ofReal_div,← ofReal_norm,Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (mul_nonneg hC hD) hm.le),hS, ← ENNReal.ofReal_toReal hZ]
  change ENNReal.ofReal (c*D/m)*(ENNReal.ofReal (T*Real.exp x)*ENNReal.ofReal Z.toReal*ENNReal.ofReal U) =
    ENNReal.ofReal ((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1))
  rw [← ENNReal.ofReal_pow (by positivity),← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hC hD) hm.le),
    ← ENNReal.ofReal_mul (by positivity : 0≤c*D/m*(T*Real.exp x)),
    ← ENNReal.ofReal_mul (by positivity : 0≤c*D/m*(T*Real.exp x)*Z.toReal)]
  congr 1
  change c*D/m*(T*Real.exp x)*Z.toReal*U=b
  rw [show c*D/m*(T*Real.exp x)*Z.toReal*U=(c*D*(T*Real.exp x)*Z.toReal*U)/m by ring]
  exact (div_eq_iff hm.ne').mpr (hV'.trans (mul_comm _ _))

end NHBandPoisson
