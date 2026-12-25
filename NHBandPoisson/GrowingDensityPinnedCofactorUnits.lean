module

public import NHBandPoisson.GrowingDensityKernelThetaShare
public import NHBandPoisson.GrowingDensityPinnedReferenceBranch
public import NHBandPoisson.GrowingDensityRootNormalizedMoments

/-! Convert the normalized mixed-determinant expression to the two
cofactor weights in the measured pinned kernel law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

theorem growingDensityPinnedMassExponent_eq_rootMassTilt {n : ℕ} (r : Fin (n+1)) (y : Fin n → ℝ) :
    growingDensityPinnedMassExponent r y =
      growingDensityRootMassTilt (pinnedProfileMass (openPathCumulativeLog y)) r := by
  have h₀ : openPathPrefixLog y 0 = 0 := by simp [openPathPrefixLog]
  have hn : openPathPrefixLog y (Fin.last n) = ∑ i, y i := by simp [openPathPrefixLog]
  unfold growingDensityRootMassTilt
  simp only [pinnedProfileMass_openPathCumulativeLog, h₀, hn, Real.exp_zero, one_mul,
    ← Real.exp_half, ← Real.exp_sub, Real.log_exp]
  unfold growingDensityPinnedMassExponent openPathPrefixLog
  have h : (∑ i, (if i.val < r.val then y i else -y i)) =
      2*(∑ i, if i.val < r.val then y i else 0) - ∑ i, y i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  linarith only [h]

private theorem growingDensityKernelBondMass_div_nonroot {n : ℕ} (r : Fin (n+1))
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) :
    kernelPathBondMassProduct μ/(∏ e : Fin n, μ (r.succAbove e)) =
      Real.exp (growingDensityRootMassTilt μ r) := by
  have h := growingDensityKernelPathMassFactor_eq_rootTilt μ hμ r (μ r)
  rw [Fin.prod_univ_succAbove μ r] at h
  have hp : (∏ e : Fin n, μ (r.succAbove e)) ≠ 0 :=
    (Finset.prod_pos fun e _ ↦ hμ _).ne'
  have hInv : μ r/(μ r*∏ e : Fin n, μ (r.succAbove e)) =
      1/(∏ e : Fin n, μ (r.succAbove e)) := by field_simp [(hμ r).ne',hp]
  rw [hInv, div_self (hμ r).ne', mul_one] at h
  unfold kernelPathBondMassProduct
  linear_combination h

def growingDensityPinCofactorConstant (W n : ℕ) (q : ℝ) : ℝ :=
  ((3*(W:ℝ))^(W*(n+1)-1))⁻¹ * kernelReferenceConstant W n q

theorem growingDensityPinAlignedCofactor_weight_eq_of_rawBranch (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) (d : Fin (k+2)) (y : Fin n → ℝ)
    (hRaw :
      let μ := pinnedProfileMass (openPathCumulativeLog y)
      let R (A : BandMatrix (k+2) (n+1)) := openKernelFullResidual (alignedPathVector (k+1) y)
        (shiftedBandMatrix A z)
      (∫⁻ A, ENNReal.ofReal (‖kernelAnchoredRowCofactor (R A*growingDensityRootNormalizedBasis r 0 μ)
          (r,0) d‖^2) ∂openMatrixLaw (k+2) (n+1)) =
        ENNReal.ofReal (kernelPathBondMassProduct μ*growingDensityPinnedRawBranchSum (k+2) r
          (decide (d≠0)) (‖z‖^2) y)) :
    ENNReal.ofReal (openPathVertexRatio y r)*
      (∫⁻ A, ENNReal.ofReal (‖growingDensityPinAlignedCofactor (k+1) z r y A d‖^2)
        ∂openMatrixLaw (k+2) (n+1)) =
      ENNReal.ofReal (growingDensityPinCofactorConstant (k+2) n (‖z‖^2)*
        growingDensityPinnedBranchPrefactor (k+2) r (decide (d≠0)) (‖z‖^2) y) := by
  let W := k+2
  let i : Site W (n+1) := (r,0)
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  let F (A : BandMatrix W (n+1)) := ENNReal.ofReal (‖growingDensityPinAlignedCofactor (k+1) z r y A d‖^2)
  let S := (3*(W:ℝ))^(W*(n+1)-1)
  let P := ∏ e : Fin n, μ (r.succAbove e)
  let L := growingDensityPinnedRawBranchSum W r (decide (d≠0)) (‖z‖^2) y
  let K := kernelReferenceConstant W n (‖z‖^2)
  let T := ∑ κ : OpenPathEdgeAssignment n, growingDensityPinnedFixedSignTableNormalizer W r
    (decide (d≠0)) κ (‖z‖^2) y
  have hμ (b : Fin (n+1)) : 0 < μ b := pinnedProfileMass_pos_of_log _ b
  have hS : 0 < S := by dsimp [S]; positivity
  have hP : 0 < P := Finset.prod_pos fun b _ ↦ hμ _
  have hSP : 0 < S*P := mul_pos hS hP
  have hCard : Fintype.card (DeletedSite i) = W*(n+1)-1 := by
    simp [DeletedSite,Fintype.card_subtype_compl,Nat.mul_comm]
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (((continuous_apply d).comp (continuous_growingDensityPinAlignedCofactor (k+1) z r y)).norm.pow 2).measurable
  dsimp only at hRaw
  have hPoint (A : BandMatrix W (n+1)) :
      ENNReal.ofReal (‖kernelAnchoredRowCofactor
        (openKernelFullResidual (alignedPathVector (k+1) y) (shiftedBandMatrix A z)*
          growingDensityRootNormalizedBasis r 0 μ) i d‖^2) = ENNReal.ofReal (S*P)*F A := by
    rw [growingDensityRootNormalizedBasis, ← Matrix.mul_assoc,
      norm_growingDensityRootCofactor_normalized_sq _ _ _ _ _ (by positivity) μ (fun b ↦ (hμ b).le)]
    change ENNReal.ofReal (((3*(W:ℝ))^Fintype.card (DeletedSite i)*P)*_) = _
    rw [hCard, ← ENNReal.ofReal_mul hSP.le]
    rfl
  change (∫⁻ A, ENNReal.ofReal (‖kernelAnchoredRowCofactor
    (openKernelFullResidual (alignedPathVector (k+1) y) (shiftedBandMatrix A z)*
      growingDensityRootNormalizedBasis r 0 μ) i d‖^2) ∂openMatrixLaw W (n+1)) =
    ENNReal.ofReal (kernelPathBondMassProduct μ*L) at hRaw
  simp_rw [hPoint] at hRaw
  rw [lintegral_const_mul _ hF] at hRaw
  have hCancel : (ENNReal.ofReal (S*P))⁻¹*ENNReal.ofReal (S*P) = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hSP).ne' ENNReal.ofReal_ne_top
  change ENNReal.ofReal (openPathVertexRatio y r)*(∫⁻ A, F A ∂openMatrixLaw W (n+1)) = _
  rw [← one_mul (∫⁻ A, F A ∂openMatrixLaw W (n+1)), ← hCancel, mul_assoc _ _ (∫⁻ A, F A ∂openMatrixLaw W (n+1)),
    hRaw, ← ENNReal.ofReal_inv_of_pos hSP, ← ENNReal.ofReal_mul (inv_nonneg.mpr hSP.le),
    ← ENNReal.ofReal_mul (openPathVertexRatio_pos _ _).le]
  have hMass := growingDensityKernelBondMass_div_nonroot r μ hμ
  change kernelPathBondMassProduct μ/P = Real.exp (growingDensityRootMassTilt μ r) at hMass
  have hExp : growingDensityPinnedMassExponent r y = growingDensityRootMassTilt μ r :=
    growingDensityPinnedMassExponent_eq_rootMassTilt r y
  have hRef : L = K*T := growingDensityPinnedRawBranchSum_eq_reference (W := W) (by dsimp [W]; omega)
    r (decide (d≠0)) (‖z‖^2) y
  congr 1
  change openPathVertexRatio y r*((S*P)⁻¹*(kernelPathBondMassProduct μ*L)) =
    (S⁻¹*K)*(Real.exp (growingDensityPinnedMassExponent r y)*openPathVertexRatio y r*T)
  rw [hRef, hExp, ← hMass]
  field_simp [hS.ne', hP.ne']

theorem growingDensityPinAlignedCofactorMix_eq_branches_of_rawBranch (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) (y : Fin n → ℝ) (u : ℝ)
    (hRaw : ∀ d : Fin (k+2),
      let μ := pinnedProfileMass (openPathCumulativeLog y)
      let R (A : BandMatrix (k+2) (n+1)) := openKernelFullResidual (alignedPathVector (k+1) y)
        (shiftedBandMatrix A z)
      (∫⁻ A, ENNReal.ofReal (‖kernelAnchoredRowCofactor (R A*growingDensityRootNormalizedBasis r 0 μ)
          (r,0) d‖^2) ∂openMatrixLaw (k+2) (n+1)) =
        ENNReal.ofReal (kernelPathBondMassProduct μ*growingDensityPinnedRawBranchSum (k+2) r
          (decide (d≠0)) (‖z‖^2) y)) :
    ENNReal.ofReal (openPathVertexRatio y r)*growingDensityPinAlignedCofactorMix (k+1) z r y u =
      ENNReal.ofReal u*ENNReal.ofReal (growingDensityPinCofactorConstant (k+2) n (‖z‖^2)*
        growingDensityPinnedBranchPrefactor (k+2) r false (‖z‖^2) y)+
      ENNReal.ofReal (1-u)*ENNReal.ofReal (growingDensityPinCofactorConstant (k+2) n (‖z‖^2)*
        growingDensityPinnedBranchPrefactor (k+2) r true (‖z‖^2) y) := by
  let D := ENNReal.ofReal (openPathVertexRatio y r)
  let C := growingDensityPinCofactorConstant (k+2) n (‖z‖^2)
  let M (b : Bool) := ENNReal.ofReal (C*growingDensityPinnedBranchPrefactor (k+2) r b (‖z‖^2) y)
  let a := growingDensityPinAlignedCofactor (k+1) z r y
  let F (d : Fin (k+2)) (A : BandMatrix (k+2) (n+1)) := ENNReal.ofReal (‖a A d‖^2)
  let μ := openMatrixLaw (k+2) (n+1)
  have hF (d : Fin (k+2)) : Measurable (F d) := ENNReal.measurable_ofReal.comp
    (((continuous_apply d).comp (continuous_growingDensityPinAlignedCofactor (k+1) z r y)).norm.pow 2).measurable
  have hWeight (d : Fin (k+2)) : D*(∫⁻ A, F d A ∂μ) = M (decide (d≠0)) :=
    growingDensityPinAlignedCofactor_weight_eq_of_rawBranch k z r d y (hRaw d)
  have hDist : D*(∫⁻ A, F 0 A ∂μ) = M false := by simpa using hWeight 0
  have hTrans : D*(∫⁻ A, ENNReal.ofReal (∑ d : Fin (k+1), ‖a A d.succ‖^2) ∂μ) =
      ((k+1:ℕ):ℝ≥0∞)*M true := by
    have hOne (d : Fin (k+1)) : D*(∫⁻ A, F d.succ A ∂μ) = M true := by
      rw [hWeight, show decide (d.succ≠0) = true from decide_eq_true (Fin.succ_ne_zero d)]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ sq_nonneg ‖a _ (Fin.succ d)‖)]
    change D*(∫⁻ A, ∑ d : Fin (k+1), F d.succ A ∂μ) = _
    rw [lintegral_finsetSum _ (fun d _ ↦ hF d.succ), Finset.mul_sum]
    simp_rw [hOne]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let Q := ∫⁻ A, ENNReal.ofReal (∑ d : Fin (k+1), ‖a A d.succ‖^2) ∂μ
  let c : ℝ≥0∞ := ((k+1:ℕ):ℝ≥0∞)
  have hc : c⁻¹*c = 1 := ENNReal.inv_mul_cancel (by dsimp [c]; positivity) (by simp [c])
  change D*(ENNReal.ofReal u*(∫⁻ A, F 0 A ∂μ)+(c⁻¹*ENNReal.ofReal (1-u))*Q) =
    ENNReal.ofReal u*M false+ENNReal.ofReal (1-u)*M true
  rw [mul_add, show D*(ENNReal.ofReal u*(∫⁻ A, F 0 A ∂μ)) =
    ENNReal.ofReal u*(D*(∫⁻ A, F 0 A ∂μ)) by ac_rfl, hDist,
    show D*((c⁻¹*ENNReal.ofReal (1-u))*Q) = (c⁻¹*ENNReal.ofReal (1-u))*(D*Q) by ac_rfl]
  change _ + (c⁻¹*ENNReal.ofReal (1-u))*(D*Q) = _
  rw [show D*Q=c*M true from hTrans]
  rw [show (c⁻¹*ENNReal.ofReal (1-u))*(c*M true) =
    (c⁻¹*c)*(ENNReal.ofReal (1-u)*M true) by ac_rfl, hc, one_mul]

end NHBandPoisson
