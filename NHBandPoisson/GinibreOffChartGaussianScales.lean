module

public import NHBandPoisson.GinibreFlatPositiveFrameStirling
public import NHBandPoisson.GinibreOffChartWishartConstants

/-! The positive-frame and compact Gaussian volumes cancel the
extensive width power in the off-chart Schur estimate. -/

@[expose] public noncomputable section

open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem ginibreOffChart_gaussian_scales_mul_eq (k l : ℕ) {w : ℕ} (hw : 0<w) :
    let b := (k:ℝ)^2/2
    let C := (2*Real.pi)^((k:ℝ)/2)*Real.pi^((k:ℝ)*((k:ℝ)-1)/2)
    (w:ℝ)^(k*k*(l+1))*ginibreFlatPositiveFrameGaussianVolume k (l+1) w*
      ((w:ℝ)^(-b))^l = (l+1:ℝ)^b*C^l*(w:ℝ)^(k*k) := by
  intro b C
  let W := (w:ℝ)
  let L := (l+1:ℝ)
  have hW : 0<W := Nat.cast_pos.mpr hw
  have hC : ginibreFlatPositiveFrameGaussianVolume k (l+1) w=L^b*(C*W^(-b))^l := by
    unfold ginibreFlatPositiveFrameGaussianVolume
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,L,b,C,W]
  rw [hC,mul_pow]
  have hPow : W^(k*k*(l+1))*(W^(-b))^l*(W^(-b))^l = W^(k*k) := by
    rw [← Real.rpow_natCast (W^(-b)) l,← Real.rpow_mul hW.le,← Real.rpow_natCast W (k*k*(l+1)),
      ← Real.rpow_add hW,← Real.rpow_add hW,← Real.rpow_natCast W (k*k)]
    congr 1
    unfold b
    push_cast
    ring
  change W^(k*k*(l+1))*(L^b*(C^l*(W^(-b))^l))*(W^(-b))^l=_
  calc
    _ = L^b*C^l*(W^(k*k*(l+1))*(W^(-b))^l*(W^(-b))^l) := by ring
    _ = _ := by rw [hPow]

theorem ginibreOffChart_width_normalization_eq
    (k l n : ℕ) (hw : 0<k+n) (q q' : ℝ) :
    let W := k+n
    let L := l+1
    let N := W*L
    let e := (W:ℝ)-(4*(k:ℝ)/3+1)
    ENNReal.ofReal (schurFlagReferenceVolumeFactor N k)*
      ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*N)*Real.exp (-e*((k:ℝ)*(L:ℝ)*q)))*
      (ginibreAlignedWishartMass (W:ℝ) q' k n)^L*
      ((complexWishartDensityConstant k n)^L*(complexWishartDensityConstant k (N-k))⁻¹)=
        ENNReal.ofReal ((W:ℝ)^(k*k*L)*Real.pi⁻¹^k*
          Real.exp ((k:ℝ)*((W:ℝ)*(L:ℝ))*(q'-q)+(4*(k:ℝ)/3+1)*(k:ℝ)*(L:ℝ)*q))*
          (complexWishartSquareDensityConstant k)^L := by
  intro W L N e
  have hW : 0<(W:ℝ) := Nat.cast_pos.mpr hw
  have hNk : k≤N := (Nat.le_add_right k n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hN : 0<N := Nat.mul_pos hw (Nat.succ_pos _)
  let Z := ENNReal.ofReal (schurFlagReferenceVolumeFactor N k)
  let Y := (complexWishartDensityConstant k (N-k))⁻¹
  let C := ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*N)*Real.exp (-e*((k:ℝ)*(L:ℝ)*q)))
  let T := ginibreAlignedWishartMass (W:ℝ) q' k n*complexWishartDensityConstant k n
  change Z*C*(ginibreAlignedWishartMass (W:ℝ) q' k n)^L*
    ((complexWishartDensityConstant k n)^L*Y)=_
  calc
    _ = (Z*Y)*(C*T^L) := by unfold T; rw [mul_pow]; ac_rfl
    _ = _ := by
      rw [show Z*Y=ENNReal.ofReal (Real.pi^(k*(N-1))) from
          ofReal_schurFlagReferenceVolumeFactor_mul_wishartDensity_inv hNk]
      unfold T
      rw [ginibreAlignedWishartMass_mul_densityConstant _ _ hW.le,mul_pow,
        ← ENNReal.ofReal_pow (by positivity)]
      unfold C
      rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0≤Real.pi^(k*(N-1))),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hPi : Real.pi^(k*N)=Real.pi^(k*(N-1))*Real.pi^k := by
        rw [← pow_add]
        congr 1
        calc
          k*N = k*((N-1)+1) := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hN)]
          _ = k*(N-1)+k := by rw [Nat.mul_add, Nat.mul_one]
      have hWN : k*N=k*k*L+(k*n)*L := by unfold N W; ring
      let E := (k:ℝ)*((W:ℝ)*(L:ℝ))*(q'-q)+(4*(k:ℝ)/3+1)*(k:ℝ)*(L:ℝ)*q
      have hExp : -e*((k:ℝ)*(L:ℝ)*q)+(L:ℝ)*((W:ℝ)*q'*(k:ℝ))=E := by unfold e E; ring
      rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
      calc
        _ = (Real.pi^(k*(N-1))*((W:ℝ)/Real.pi)^(k*N)*(W:ℝ)⁻¹^(k*n*L))*
            Real.exp E := by rw [← hExp,Real.exp_add]; ring
        _ = _ := by
          rw [div_pow,hPi,hWN,inv_pow,pow_add (W:ℝ)]
          have hPiInv : Real.pi ^ k * (1 / Real.pi) ^ k = 1 := by
            rw [← mul_pow, mul_one_div_cancel Real.pi_pos.ne', one_pow]
          field_simp [hW.ne', Real.pi_pos.ne']
          rw [hPiInv, one_mul]
          congr 1
          unfold E
          ring

end NHBandPoisson
