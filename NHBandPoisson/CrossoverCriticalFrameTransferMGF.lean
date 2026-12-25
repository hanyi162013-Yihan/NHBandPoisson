module

public import NHBandPoisson.GinibreFrameTrueTransferTail
public import NHBandPoisson.GinibreFrameQuadraticRemainderTransfer

/-! Transfer maxima have uniform exponential moments on a bounded
aspect ratio. The true law needs only a lower bound for its normalizer. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "U[" k "," n "]" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

theorem exists_lintegral_exp_ginibreFrameQuadraticTransfer_le_of_ratio_le
    {δ D : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (C : ℝ≥0∞) (A B : ℝ), C≠⊤ ∧ 0<A ∧ 0<B ∧
      ∀ {n : ℕ} {q W : ℝ} (_hq : 0≤q) (_hBulk : q≤1-δ) (_hW : 0<W), (n+1:ℝ)/W≤D →
        ∀ (j : ℕ) {t : ℝ}, 0≤t →
          let h := (n+1:ℝ)/W
          (∫⁻ x, ENNReal.ofReal (Real.exp (t*ginibreFrameTangentDisjointTransferLog j x))
            ∂ginibreFrameQuadraticTangentMeasure k n q W)≤
              C*ENNReal.ofReal (Real.exp (A*t*j*Real.sqrt h+B*t^2*h)) := by
  obtain ⟨C,hC,hD⟩ := exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le (H:=D) hδ hδ' (k+1) 2
  obtain ⟨A,B,hA,hB,hG⟩ := exists_lintegral_exp_ginibreFrameHierarchicalTransfer_le hδ hδ' (k+1)
  refine ⟨C^(1/2:ℝ),A,2*B,ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC,hA,by positivity,?_⟩
  intro n q W hq hBulk hW hh j t ht h
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  let μ := ginibreFrameHierarchicalLaw n q W hK (k+1)
  let ν := ginibreFrameQuadraticTangentMeasure k n q W
  let D := ginibreFrameHierarchicalDensity n q W (k+1)
  let F (x : Fin n → HermitianMatrixCoordinates (k+1)) :=
    ENNReal.ofReal (Real.exp (t*ginibreFrameClosedDisjointTransferLog j x))
  have hDmeas : Measurable D := measurable_ginibreFrameHierarchicalDensity q W (k+1)
  have hF : Measurable F := (Real.measurable_exp.comp
    ((measurable_ginibreFrameClosedDisjointTransferLog j).const_mul t)).ennreal_ofReal
  change (∫⁻ x, F (ginibreFrameQuadraticReadout x) ∂ν)≤_
  rw [← lintegral_map hF measurable_ginibreFrameQuadraticReadout,
    map_ginibreFrameQuadraticTangentMeasure_eq_hierarchical hq hδ hδ' hBulk hW,
    lintegral_withDensity_eq_lintegral_mul _ hDmeas hF]
  change (∫⁻ x, D x*F x ∂μ)≤_
  have hF₂ : (∫⁻ x, F x^2 ∂μ)≤
      ENNReal.ofReal (Real.exp (A*(2*t)*j*Real.sqrt h+B*(2*t)^2*h)) := by
    have hSq (x : Fin n → HermitianMatrixCoordinates (k+1)) : F x^2=ENNReal.ofReal
        (Real.exp ((2*t)*ginibreFrameClosedDisjointTransferLog j x)) := by
      unfold F
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      norm_num
      congr 2
      ring
    simp only [hSq]
    exact hG hq hBulk hW j (by positivity)
  refine (ginibreLIntegral_mul_le_sq μ hDmeas.aemeasurable hF.aemeasurable).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow (hD hq hBulk hW hh) (by norm_num))
      (ENNReal.rpow_le_rpow hF₂ (by norm_num))).trans_eq ?_)
  rw [ginibreOfReal_exp_rpow_half]
  congr 3
  ring

theorem exists_lintegral_exp_ginibreFrameTrueTransfer_le_of_ratio_le
    {δ D : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {m : ℝ≥0∞} (hm : m≠0) :
    ∃ (ε₀ : ℝ) (C : ℝ≥0∞) (A B : ℝ),
      0<ε₀ ∧ C≠⊤ ∧ 0<A ∧ 0<B ∧
      ∀ {n W : ℕ}, 3≤n+1 → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤D →
        m≤ginibreFrameTrueTangentMeasure k n W q Set.univ →
          ∀ (j : ℕ) {t : ℝ}, 0≤t →
            let h := (n+1:ℝ)/W
            (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
              ENNReal.ofReal (Real.exp (t*ginibreFrameTangentDisjointTransferLog j x))
                ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤
                  C*ENNReal.ofReal (Real.exp (A*t*j*Real.sqrt h+B*t^2*h)) := by
  obtain ⟨ε₀,C,hε,hC,hR⟩ :=
    exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le (H:=D) hδ hδ' k 2
  obtain ⟨E,A,B,hE,hA,hB,hQ⟩ :=
    exists_lintegral_exp_ginibreFrameQuadraticTransfer_le_of_ratio_le (D:=D) hδ hδ' k
  refine ⟨ε₀,m⁻¹*(ENNReal.ofReal C)^(1/2:ℝ)*E^(1/2:ℝ),A,2*B,hε,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hE),hA,by positivity,?_⟩
  intro n W hL hW q ε hq hBulk hε₀ hCut hh hMass j u hu h
  let S := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let ν := ginibreFrameQuadraticTangentMeasure k n q W
  let R := ginibreFrameRemainderDensity (k:=k) (n:=n) W q
  let F (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    ENNReal.ofReal (Real.exp (u*ginibreFrameTangentDisjointTransferLog j x))
  have hS : MeasurableSet S := measurableSet_ginibreFrameClippingBox _
  have hF : Measurable F := (Real.measurable_exp.comp
    ((measurable_ginibreFrameTangentDisjointTransferLog j).const_mul u)).ennreal_ofReal
  have hRmeas : Measurable R := measurable_ginibreFrameRemainderDensity W q
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hInv : (ginibreFrameTrueTangentMeasure k n W q Set.univ)⁻¹≤m⁻¹ :=
    ENNReal.inv_le_inv.mpr hMass
  have hR₂ : (∫⁻ x in S, R x^2 ∂ν)≤ENNReal.ofReal C := by
    have he (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
        R x^2=ENNReal.ofReal (Real.exp (-2*(W:ℝ)*ginibreFrameExactClosedRemainder q x)) := by
      unfold R
      rw [ginibreFrameRemainderDensity_eq_exp,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      norm_num
      congr 2
      ring
    simp only [he]
    exact hR hL hq hBulk hW' hε₀ hCut hh
  have hF₂ : (∫⁻ x in S, F x^2 ∂ν)≤
      E*ENNReal.ofReal (Real.exp (A*(2*u)*j*Real.sqrt h+B*(2*u)^2*h)) := by
    have he (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
        F x^2=ENNReal.ofReal (Real.exp ((2*u)*ginibreFrameTangentDisjointTransferLog j x)) := by
      unfold F
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      norm_num
      congr 2
      ring
    simp only [he]
    exact (setLIntegral_le_lintegral _ _).trans (hQ hq hBulk hW' hh j (by positivity))
  change (∫⁻ x in S, F x ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤_
  rw [setLIntegral_ginibreFrameNormalizedTrue_eq_quadratic W q hS hF]
  refine (mul_le_mul' hInv ((ginibreLIntegral_mul_le_sq (ν.restrict S) hRmeas.aemeasurable hF.aemeasurable).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hR₂ (by norm_num)) (ENNReal.rpow_le_rpow hF₂ (by norm_num))))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ginibreOfReal_exp_rpow_half,← mul_assoc,← mul_assoc]
  congr 3
  ring

end NHBandPoisson
