module

public import NHBandPoisson.GinibreFrameTangentFourierDeterminant
public import NHBandPoisson.GinibreFlatPositiveFrameStirling
public import NHBandPoisson.GinibreDenseCoareaConstant

/-! Exact normalization of the marked tangent partition relative to the
Wishart saddle scale, including the pinned constant-mode factor. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem card_ginibreHermitianComponent (k : ℕ) :
    Fintype.card (GinibreHermitianComponent k)=k*k := by
  simp only [GinibreHermitianComponent,Fintype.card_sum,Fintype.card_fin,card_ginibreFlagLowerEntry]
  have h := two_mul_ginibreTriangularDimension_add k
  omega

private theorem ginibreWishartLogConstant_eq_frobenius (k : ℕ) :
    ginibreWishartLogConstant k=(k:ℝ)^2/2*Real.log (2*Real.pi)-
      (ginibreTriangularDimension k:ℝ)*Real.log 2 := by
  have hd : 2*(ginibreTriangularDimension k:ℝ)+k=(k:ℝ)*(k:ℝ) := by
    exact_mod_cast two_mul_ginibreTriangularDimension_add k
  have he : (ginibreTriangularDimension k:ℝ)= (k:ℝ)*((k:ℝ)-1)/2 := by
    linarith only [hd]
  rw [ginibreWishartLogConstant,he,Real.log_mul (by norm_num) Real.pi_ne_zero]
  ring

theorem ginibreTangentFourierDeterminant_pos {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (n : ℕ) :
    0<ginibreTangentFourierDeterminant n q := by
  have h := (posDef_ginibrePinnedTangentHessian hq hδ hδ' hBulk n).det_pos
  rw [det_ginibrePinnedTangentHessian] at h
  exact (div_pos_iff_of_pos_right (by positivity : 0<(n+1:ℝ))).mp h

theorem ginibreFrameTangentFreePartition_eq_fourierNormalization (k n W : ℕ)
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    ginibreFrameTangentFreePartition k n q W =
      ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (n+1) W*
        (Real.sqrt (ginibreTangentFourierDeterminant n q))⁻¹^(k*k)) := by
  let D := ginibreTangentFourierDeterminant n q
  let N := (n+1:ℝ)
  let πW := 2*Real.pi/(W:ℝ)
  let a := (Real.sqrt (D/N))⁻¹*(Real.sqrt πW)^n
  let p := ginibreTriangularDimension k
  let b := ((2:ℝ)^p)^n
  let G := ginibreFlatPositiveFrameGaussianVolume k (n+1) W
  let d := (Real.sqrt D)⁻¹^(k*k)
  let Z := ginibreFrameTangentFreePartition k n q W
  have hD : 0<D := ginibreTangentFourierDeterminant_pos hq hδ hδ' hBulk n
  have hN : 0<N := by unfold N; positivity
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hπW : 0<πW := by unfold πW; positivity
  have hA : 0<a := by unfold a; positivity
  have hB : 0<b := by unfold b; positivity
  have hG : 0<G := ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW
  have hd : 0<d := by unfold d; positivity
  have hScalar := ginibreScalarTangentPartition_eq_pinnedDet (n:=n) hq hδ hδ' hBulk hW'
  rw [det_ginibrePinnedTangentHessian] at hScalar
  have hProduct := ginibreFrameTangentFreePartition_mul_coordinateFactor k n q W
  rw [card_ginibreHermitianComponent,hScalar,ginibreFrobeniusCoordinateVolumeFactor,
    card_ginibreFlagLowerEntry] at hProduct
  have hNum : ENNReal.ofReal b*Z=ENNReal.ofReal (a^(k*k)) := by
    rw [ENNReal.ofReal_pow hA.le]
    unfold b
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal (2:ℝ)=2 by norm_num]
    exact hProduct
  have hReal : a^(k*k)=b*(G*d) := by
    apply (Real.log_injOn_pos (pow_pos hA _) (mul_pos hB (mul_pos hG hd)))
    rw [Real.log_pow,Real.log_mul hB.ne' (mul_pos hG hd).ne',Real.log_mul hG.ne' hd.ne',
      show Real.log G=_ from log_ginibreFlatPositiveFrameGaussianVolume _ (Nat.succ_pos _) hW]
    unfold a b d
    rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,
      Real.log_sqrt (by positivity),Real.log_div hD.ne' hN.ne',
      Real.log_pow,Real.log_sqrt hπW.le,Real.log_pow,Real.log_pow,
      Real.log_pow,Real.log_inv,Real.log_sqrt hD.le]
    unfold ginibreFlatPositiveFrameGaussianLog
    rw [ginibreWishartLogConstant_eq_frobenius]
    unfold πW N p
    rw [Real.log_div (by positivity) hW'.ne']
    push_cast
    ring
  rw [hReal,ENNReal.ofReal_mul hB.le] at hNum
  change Z=ENNReal.ofReal (G*d)
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top).mp hNum

end NHBandPoisson
