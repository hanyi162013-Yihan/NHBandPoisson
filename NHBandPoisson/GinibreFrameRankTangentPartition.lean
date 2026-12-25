module

public import NHBandPoisson.GinibreCyclicRowTangentUnits
public import NHBandPoisson.GinibreScalarTangentFreeLaw

/-! The scalar diagonal partition and the additive shear scale multiply
to the ratio of successive Frobenius tangent partitions. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace NHBandPoisson

theorem ginibreFrameTangentFreePartition_rank_step {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (k n : ℕ) :
    ginibreFrameTangentFreePartition (k+1) n q W =
      ginibreFrameTangentFreePartition k n q W *
        ginibreScalarTangentPartition n q W *
        ENNReal.ofReal (ginibreCyclicAdditiveRowScale k n q W) := by
  let Z := ginibreScalarTangentPartition n q W
  let A := (ginibreFrobeniusCoordinateVolumeFactor k)^n
  let B := (2:ℝ≥0∞)^(n*k)
  obtain ⟨_,hZ,_⟩ := ginibreScalarTangentFreeLaw_density hq hδ hδ' hBulk hW n
  have hD : ginibreTriangularDimension (k+1)=ginibreTriangularDimension k+k := by
    unfold ginibreTriangularDimension
    rw [Fin.sum_univ_castSucc]
    rfl
  have hVol : (ginibreFrobeniusCoordinateVolumeFactor (k+1))^n=A*B := by
    simp only [A,B,ginibreFrobeniusCoordinateVolumeFactor,card_ginibreFlagLowerEntry,hD,pow_add,mul_pow]
    rw [← pow_mul (2:ℝ≥0∞) k n,Nat.mul_comm k n]
  have hA : A≠0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  have hA' : A≠⊤ := ENNReal.pow_ne_top (ginibreFrobeniusCoordinateVolumeFactor_ne_top _)
  have hB : B≠0 := pow_ne_zero _ (by norm_num)
  have hB' : B≠⊤ := ENNReal.pow_ne_top (by norm_num)
  have hAB : A*B≠0 := mul_ne_zero hA hB
  have hAB' : A*B≠⊤ := ENNReal.mul_ne_top hA' hB'
  have hRow := ginibreCyclicAdditiveRowScale_eq_tangentUnits hq hδ hδ' hBulk hW k n
  have hScale : ENNReal.ofReal (ginibreCyclicAdditiveRowScale k n q W)=Z^(2*k)*B⁻¹ := by
    rw [hRow,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hZ,
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,div_eq_mul_inv,mul_pow,
      ← pow_mul,ENNReal.inv_pow,← pow_mul]
    change _ = _ *((2:ℝ≥0∞)^(n*k))⁻¹
    rw [ENNReal.inv_pow]
  have hPrev := ginibreFrameTangentFreePartition_mul_coordinateFactor k n q W
  rw [card_ginibreHermitianComponent] at hPrev
  change A*ginibreFrameTangentFreePartition k n q W=Z^(k*k) at hPrev
  apply (ENNReal.mul_right_inj hAB hAB').mp
  rw [← hVol,ginibreFrameTangentFreePartition_mul_coordinateFactor,card_ginibreHermitianComponent,
    hVol,hScale]
  calc
    _ = Z^(k*k)*Z*Z^(2*k) := by
      rw [← pow_succ,← pow_add]
      congr 1
      ring
    _ = _ := by
      change _ = A*B*(ginibreFrameTangentFreePartition k n q W*Z*(Z^(2*k)*B⁻¹))
      symm
      calc
        _ = (A*ginibreFrameTangentFreePartition k n q W)*Z*Z^(2*k)*(B*B⁻¹) := by ac_rfl
        _ = _ := by rw [hPrev,ENNReal.mul_inv_cancel hB hB',mul_one]

end NHBandPoisson
