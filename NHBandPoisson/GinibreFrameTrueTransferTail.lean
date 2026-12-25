module

public import NHBandPoisson.GinibreFrameQuadraticTransferTail
public import NHBandPoisson.GinibreFrameTrueTangentMeasure

/-! The true normalized frame law inherits the interval tail on the
fixed chart by a square moment of the Taylor likelihood. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameRemainderDensity (W : ℕ) (q : ℝ) (x : U) : ℝ≥0∞ :=
  ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x) /
    ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W x)

theorem measurable_ginibreFrameRemainderDensity (W : ℕ) (q : ℝ) :
    Measurable (ginibreFrameRemainderDensity (k:=k) (n:=n) W q) :=
  ((measurable_ginibreFrameClosedLikelihood W q).comp measurable_ginibreFrameTangentFreeCoordinates).div
    (measurable_ginibreFrameQuadraticLikelihood q W).ennreal_ofReal

theorem ofReal_quadraticLikelihood_mul_ginibreFrameRemainderDensity (W : ℕ) (q : ℝ) (x : U) :
    ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W x)*ginibreFrameRemainderDensity W q x =
      ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x) := by
  let a := ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W x)
  have ha : a≠0 := (ENNReal.ofReal_pos.mpr (mul_pos
    (ginibreFrameDiagonalJacobian_pos _) (Real.exp_pos _))).ne'
  change a*(_/a)=_
  rw [div_eq_mul_inv,mul_left_comm a,ENNReal.mul_inv_cancel ha ENNReal.ofReal_ne_top,mul_one]

theorem ginibreFrameRemainderDensity_eq_exp (W : ℕ) (q : ℝ) (x : U) :
    ginibreFrameRemainderDensity W q x =
      ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q x)) := by
  let a := ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W x)
  have ha : a≠0 := (ENNReal.ofReal_pos.mpr (mul_pos
    (ginibreFrameDiagonalJacobian_pos _) (Real.exp_pos _))).ne'
  have hEq : a*ginibreFrameRemainderDensity W q x=
      a*ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q x)) := by
    rw [ofReal_quadraticLikelihood_mul_ginibreFrameRemainderDensity,ginibreFrameClosedLikelihood_eq_exp]
    dsimp only
    rw [ginibreFrameSuccessiveClosure_jacobian_eq_diagonal,ginibreFrameAdditiveCloseCoordinates_tangent]
    unfold a ginibreFrameQuadraticLikelihood
    rw [ENNReal.ofReal_mul (ginibreFrameDiagonalJacobian_pos _).le,mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,ginibreFrameQuadraticClosureCost_eq]
    change ENNReal.ofReal (ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x))*
        ENNReal.ofReal (Real.exp (-(W:ℝ)*(ginibrePositiveFrameQuadratic q (ginibreFrameClosedTangentField x)+
          ginibreFrameExactClosedRemainder q x-ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x))))=_
    congr 3
    ring
  have h := congrArg (fun b : ℝ≥0∞ ↦ a⁻¹*b) hEq
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top,one_mul] using h

theorem setLIntegral_ginibreFrameNormalizedTrue_eq_quadratic (W : ℕ) (q : ℝ)
    {S : Set U} (hS : MeasurableSet S) {f : U → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in S, f x ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)=
      (ginibreFrameTrueTangentMeasure k n W q Set.univ)⁻¹*
        ∫⁻ x in S, ginibreFrameRemainderDensity W q x*f x ∂ginibreFrameQuadraticTangentMeasure k n q W := by
  rw [setLIntegral_ginibreFrameNormalizedTrueTangentMeasure W q hS hf,ginibreFrameQuadraticTangentMeasure,
    restrict_withDensity hS]
  have hDf : Measurable (fun x ↦ ginibreFrameRemainderDensity W q x*f x) :=
    (measurable_ginibreFrameRemainderDensity W q).mul hf
  rw [lintegral_withDensity_eq_lintegral_mul _
    (measurable_ginibreFrameQuadraticLikelihood q W).ennreal_ofReal hDf]
  simp_rw [Pi.mul_apply,← mul_assoc,ofReal_quadraticLikelihood_mul_ginibreFrameRemainderDensity]

theorem exists_lintegral_exp_ginibreFrameTrueTransfer_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞) (A B : ℝ),
      0<ε₀ ∧ 0<η ∧ C≠⊤ ∧ 0<A ∧ 0<B ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
          ∀ (j : ℕ) {t : ℝ}, 0≤t →
            let h := (n+1:ℝ)/W
            (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
              ENNReal.ofReal (Real.exp (t*ginibreFrameTangentDisjointTransferLog j x))
                ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤
                  C*ENNReal.ofReal (Real.exp (A*t*j*Real.sqrt h+B*t^2*h)) := by
  obtain ⟨W₀,η,hη,hMass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  obtain ⟨ε₀,C,hε,hC,hR⟩ := exists_lintegral_ginibreFrameExactClosedRemainder_le hδ hδ' k 2
  obtain ⟨D,A,B,hD,hA,hB,hQ⟩ := exists_lintegral_exp_ginibreFrameQuadraticTransfer_le hδ hδ' k
  refine ⟨W₀,ε₀,min η 1,2*(ENNReal.ofReal C)^(1/2:ℝ)*D^(1/2:ℝ),A,2*B,hε,
    lt_min hη zero_lt_one,ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD),hA,by positivity,?_⟩
  intro n W hL hW₀ hW q ε hq hBulk hε₀ hCut hh j t ht h
  let S := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let ν := ginibreFrameQuadraticTangentMeasure k n q W
  let R := ginibreFrameRemainderDensity (k:=k) (n:=n) W q
  let F (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    ENNReal.ofReal (Real.exp (t*ginibreFrameTangentDisjointTransferLog j x))
  have hS : MeasurableSet S := measurableSet_ginibreFrameClippingBox _
  have hF : Measurable F := (Real.measurable_exp.comp
    ((measurable_ginibreFrameTangentDisjointTransferLog j).const_mul t)).ennreal_ofReal
  have hRmeas : Measurable R := measurable_ginibreFrameRemainderDensity W q
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hInv : (ginibreFrameTrueTangentMeasure k n W q Set.univ)⁻¹≤2 :=
    (ENNReal.inv_le_inv.mpr (hMass hL hW₀ hW (hh.trans (min_le_left _ _)) hq hBulk).1).trans_eq (inv_inv _)
  have hR₂ : (∫⁻ x in S, R x^2 ∂ν)≤ENNReal.ofReal C := by
    have he (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
        R x^2=ENNReal.ofReal (Real.exp (-2*(W:ℝ)*ginibreFrameExactClosedRemainder q x)) := by
      unfold R
      rw [ginibreFrameRemainderDensity_eq_exp,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      norm_num
      congr 2
      ring
    simp only [he]
    exact hR hL hq hBulk hW' hε₀ hCut (hh.trans (min_le_right _ _))
  have hF₂ : (∫⁻ x in S, F x^2 ∂ν)≤
      D*ENNReal.ofReal (Real.exp (A*(2*t)*j*Real.sqrt h+B*(2*t)^2*h)) := by
    have he (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
        F x^2=ENNReal.ofReal (Real.exp ((2*t)*ginibreFrameTangentDisjointTransferLog j x)) := by
      unfold F
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      norm_num
      congr 2
      ring
    simp only [he]
    exact (setLIntegral_le_lintegral _ _).trans (hQ hq hBulk hW' (hh.trans (min_le_right _ _)) j (by positivity))
  change (∫⁻ x in S, F x ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤_
  rw [setLIntegral_ginibreFrameNormalizedTrue_eq_quadratic W q hS hF]
  refine (mul_le_mul' hInv ((ginibreLIntegral_mul_le_sq (ν.restrict S) hRmeas.aemeasurable hF.aemeasurable).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hR₂ (by norm_num)) (ENNReal.rpow_le_rpow hF₂ (by norm_num))))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ginibreOfReal_exp_rpow_half,← mul_assoc,← mul_assoc]
  congr 3
  ring

theorem exists_ginibreFrameTrueTransfer_tail
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞) (A B : ℝ),
      0<ε₀ ∧ 0<η ∧ C≠⊤ ∧ 0<A ∧ 0<B ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
          ∀ (j : ℕ) {s : ℝ}, 0≤s →
            let h := (n+1:ℝ)/W
            ((ginibreFrameNormalizedTrueTangentMeasure k n W q).restrict
                (ginibreFrameClippingBox (k:=k) (n:=n) ε))
              {x | A*j*Real.sqrt h+s≤ginibreFrameTangentDisjointTransferLog j x}≤
                C*ENNReal.ofReal (Real.exp (-(s^2/(B*h)))) := by
  obtain ⟨W₀,ε₀,η,C,A,B,hε,hη,hC,hA,hB,hM⟩ := exists_lintegral_exp_ginibreFrameTrueTransfer_le hδ hδ' k
  refine ⟨W₀,ε₀,η,C,A,4*B,hε,hη,hC,hA,by positivity,?_⟩
  intro n W hL hW₀ hW q ε hq hBulk hε₀ hCut hh j s hs h
  let μ := (ginibreFrameNormalizedTrueTangentMeasure k n W q).restrict
    (ginibreFrameClippingBox (k:=k) (n:=n) ε)
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hb : 0<B*h := by unfold h; positivity
  have h := ginibreMeasure_ge_of_exp_bound μ
    (measurable_ginibreFrameTangentDisjointTransferLog j) (C:=C) (a:=A*j*Real.sqrt h) hb
    (fun ht ↦ (hM hL hW₀ hW hq hBulk hε₀ hCut hh j ht).trans_eq (by congr 3; ring)) hs
  simpa only [mul_assoc] using h

end NHBandPoisson
