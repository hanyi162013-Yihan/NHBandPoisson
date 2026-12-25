module

public import NHBandPoisson.GinibreFrameHierarchicalCoarea
public import NHBandPoisson.GinibreFrameQuadraticRemainderTransfer
public import NHBandPoisson.GinibreFrameSuccessiveClosureIntegral

/-! The quadratic likelihood in additive coordinates and the product of
closing ratios define the same measure on free triangular coordinates. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates (k+1))
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameQuadraticReadout (u : U) : X :=
  (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates u)).1

theorem measurable_ginibreFrameQuadraticReadout :
    Measurable (ginibreFrameQuadraticReadout (k:=k) (n:=n)) :=
  (measurable_ginibreFrameSuccessiveClosure n (k+1)).fst.comp
    measurable_ginibreFrameTangentFreeCoordinates

set_option maxHeartbeats 2300000 in
theorem lintegral_ginibreFrameQuadraticHaarWeight_eq_tangent
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ginibreFrameQuadraticHaarWeight q W x*f x)=
      ginibreFrameTangentFreePartition (k+1) n q W *
        ∫⁻ u, f (ginibreFrameQuadraticReadout u) ∂ginibreFrameQuadraticTangentMeasure k n q W := by
  let S := ginibreFrameSuccessiveClosure n (k+1)
  let R := ginibreFrameTangentFreeCoordinates (k:=k+1) (n:=n)
  let Q := ginibrePositiveFrameQuadratic (k:=k+1) (L:=n+1) q
  let A := ginibreFrameAdditiveCloseCoordinates (k:=k+1) (n:=n)
  let B := ginibreFrameCloseCoordinates (k:=k+1) (n:=n)
  let G (x : X) := ENNReal.ofReal (Real.exp (-W*Q (B x)))
  let J := ginibreFrameDiagonalJacobian (k:=k+1) (n:=n)
  let H (x : X) := ENNReal.ofReal (J x*Real.exp (-(W*(Q (B (S x).1)-Q (A x)))))
  let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
  let Z := ginibreFrameTangentFreePartition (k+1) n q W
  have hR : Measurable R := measurable_ginibreFrameTangentFreeCoordinates
  have hS : Measurable (fun x ↦ (S x).1) := (measurable_ginibreFrameSuccessiveClosure n (k+1)).fst
  have hB : Measurable B := measurable_ginibreFrameCloseCoordinates
  have hA : Measurable A := continuous_ginibreFrameAdditiveCloseCoordinates.measurable
  have hQ : Measurable Q := (continuous_ginibrePositiveFrameQuadratic q).measurable
  have hG : Measurable G := (Real.measurable_exp.comp ((hQ.comp hB).const_mul (-W))).ennreal_ofReal
  have hH : Measurable H := (measurable_ginibreFrameDiagonalJacobian.mul
    (Real.measurable_exp.comp (((hQ.comp (hB.comp hS)).sub (hQ.comp hA)).const_mul W).neg)).ennreal_ofReal
  let F (x : X) := H x*f (S x).1
  have hF : Measurable F := hH.mul (hf.comp hS)
  have hL (u : U) : ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W u)=H (R u) := by
    unfold ginibreFrameQuadraticLikelihood H
    rw [ginibreFrameQuadraticClosureCost_eq]
    change ENNReal.ofReal (J (R u)*Real.exp (-(W*(Q (B (S (R u)).1)-
      Q (ginibrePositiveFrameTangentField u)))))=_
    rw [← ginibreFrameAdditiveCloseCoordinates_tangent u]
  obtain ⟨hZ₀,hZ₁,hLaw⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=n) hq hδ hδ' hBulk hW
  simp only [ginibreFrameQuadraticHaarWeight,ENNReal.ofReal_mul (Real.exp_nonneg _),mul_assoc]
  have hGf : Measurable (fun x ↦ G x*f x) := hG.mul hf
  change (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i)))*(G x*f x))=_
  rw [lintegral_ginibreFrameHaar_eq_successiveClosure n (k+1) hGf]
  change (∫⁻ x, (S x).2*(G (S x).1*f (S x).1))=
    Z*∫⁻ u, f (ginibreFrameQuadraticReadout u) ∂ginibreFrameQuadraticTangentMeasure k n q W
  unfold ginibreFrameQuadraticTangentMeasure
  have hf' : Measurable (fun u ↦ f (ginibreFrameQuadraticReadout u)) :=
    hf.comp measurable_ginibreFrameQuadraticReadout
  rw [lintegral_withDensity_eq_lintegral_mul _
    (measurable_ginibreFrameQuadraticLikelihood q W).ennreal_ofReal
    hf']
  simp only [Pi.mul_apply,hL]
  change _=Z*∫⁻ u, F (R u) ∂μ
  change Z≠0 at hZ₀
  change Z≠⊤ at hZ₁
  change μ.map R=Z⁻¹ • volume.withDensity (ginibreFrameTangentFreeWeight q W) at hLaw
  rw [← lintegral_map hF hR,hLaw,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel hZ₀ hZ₁,one_mul,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ginibreFrameTangentFreeWeight q W) hF]
  apply lintegral_congr
  intro x
  rw [show (S x).2=ENNReal.ofReal (J x) from ginibreFrameSuccessiveClosure_jacobian_eq_diagonal n (k+1) x]
  change ENNReal.ofReal (J x)*(ENNReal.ofReal (Real.exp (-W*Q (B (S x).1)))*f (S x).1) =
    ENNReal.ofReal (Real.exp (-W*Q (A x)))*(H x*f (S x).1)
  unfold H
  rw [ENNReal.ofReal_mul (ginibreFrameDiagonalJacobian_pos x).le]
  simp only [← mul_assoc]
  congr 1
  rw [mul_comm (ENNReal.ofReal (Real.exp (-W*Q (A x)))) (ENNReal.ofReal (J x)),mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg (-W*Q (A x))),← Real.exp_add]
  have he : -W*Q (A x)+-(W*(Q (B (S x).1)-Q (A x)))= -W*Q (B (S x).1) := by ring
  rw [he]

theorem map_ginibreFrameQuadraticTangentMeasure_eq_hierarchical
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
    (ginibreFrameQuadraticTangentMeasure k n q W).map ginibreFrameQuadraticReadout =
      (ginibreFrameHierarchicalLaw n q W hK (k+1)).withDensity
        (ginibreFrameHierarchicalDensity n q W (k+1)) := by
  intro hK
  let μ := ginibreFrameQuadraticTangentMeasure k n q W
  let ν := ginibreFrameHierarchicalLaw n q W hK (k+1)
  let D := ginibreFrameHierarchicalDensity n q W (k+1)
  let Z := ginibreFrameTangentFreePartition (k+1) n q W
  have hD : Measurable D := measurable_ginibreFrameHierarchicalDensity q W (k+1)
  have hR : Measurable (ginibreFrameQuadraticReadout (k:=k) (n:=n)) := measurable_ginibreFrameQuadraticReadout
  have h (f : X → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f x ∂μ.map ginibreFrameQuadraticReadout)=∫⁻ x, f x ∂ν.withDensity D := by
    rw [lintegral_map hf hR,lintegral_withDensity_eq_lintegral_mul _ hD hf]
    have he := (lintegral_ginibreFrameQuadraticHaarWeight_eq_tangent hq hδ hδ' hBulk hW hf).symm.trans
      (lintegral_ginibreFrameQuadraticHaarWeight_eq_hierarchical hq hδ hδ' hBulk hW (k+1) hf)
    obtain ⟨hZ₀,hZ₁,_⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=n) hq hδ hδ' hBulk hW
    change Z*(∫⁻ u, f (ginibreFrameQuadraticReadout u) ∂μ)=Z*(∫⁻ x, D x*f x ∂ν) at he
    have hEq := congrArg (fun s : ℝ≥0∞ ↦ Z⁻¹*s) he
    change Z≠0 at hZ₀
    change Z≠⊤ at hZ₁
    simpa only [← mul_assoc,ENNReal.inv_mul_cancel hZ₀ hZ₁,one_mul,Pi.mul_apply] using hEq
  apply Measure.ext
  intro s hs
  have he := h (s.indicator 1) (measurable_const.indicator hs)
  rwa [lintegral_indicator_one hs,lintegral_indicator_one hs] at he

end NHBandPoisson
