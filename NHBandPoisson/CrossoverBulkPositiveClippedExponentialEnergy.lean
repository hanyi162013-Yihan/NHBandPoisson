module

public import NHBandPoisson.CrossoverBulkPositiveClippedDensity
public import NHBandPoisson.CrossoverBulkPositiveQuadraticExponentialEnergy

/-! The closed positive energy has uniform exponential moments under
the retained physical likelihood at every bounded aspect ratio. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

set_option maxHeartbeats 4300000 in
theorem exists_lintegral_exp_crossoverBulkClippedPositiveEnergy_le
    {δ H A : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A) (k : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ : ℝ) (B : ℝ≥0∞),0<ε₀ ∧ B≠⊤ ∧
      ∀ {l W : ℕ},3≤l+1 → W₀≤W → 0<W → (l+1:ℝ)/W≤H →
      ∀ {q ε : ℝ},0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
      ∀ hK : (ginibreCyclicComplexRowCovariance l q (W:ℝ)).PosDef,
      let μ := ginibreFrameHierarchicalLaw l q W hK (k+1)
      let w := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l) ε q (W:ℝ)
      (∫⁻ x,ENNReal.ofReal (Real.exp
        (A*ginibreFrameFieldEnergy (ginibreFrameCloseCoordinates (k:=k+1) x))) ∂μ.withDensity w)≤B := by
  obtain ⟨ε₀,C,hε₀,_,hL⟩ := exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le
    (H:=H) hδ hδ₁ k 2
  obtain ⟨W₀,B,hB,hEnergy⟩ := exists_lintegral_exp_crossoverBulkQuadraticPositiveEnergy_le
    (H:=H) hδ hδ₁ (A:=2*A) (by positivity) k
  refine ⟨W₀,ε₀,ENNReal.ofReal C+B,hε₀,ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hB⟩,?_⟩
  intro l W hl hW₀ hW hRatio q ε hq hBulk hε hε' hK μ w
  let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
  let Q := ginibreFrameQuadraticTangentMeasure k l q (W:ℝ)
  let w₀ := crossoverBulkPositiveClippedLikelihood (k:=k) (l:=l) ε q (W:ℝ)
  let F (x : Fin l→HermitianMatrixCoordinates (k+1)) := ENNReal.ofReal (Real.exp
    (A*ginibreFrameFieldEnergy (ginibreFrameCloseCoordinates (k:=k+1) x)))
  have hF : Measurable F :=
    ((measurable_ginibreFrameFieldEnergy.comp measurable_ginibreFrameCloseCoordinates).const_mul A).exp.ennreal_ofReal
  have hw : Measurable w₀ :=
    (((measurable_ginibreFrameExactClosedRemainder q).const_mul (-(W:ℝ))).exp.ennreal_ofReal).indicator
      (measurableSet_ginibreFrameClippingBox ε)
  change (∫⁻ x,F x ∂μ.withDensity w)≤_
  rw [← map_crossoverBulkPositiveClippedReferenceDensity (k:=k) hδ hδ₁ hq hBulk W hW ε hK,
    lintegral_map hF e.measurable,ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,
    restrict_withDensity (measurableSet_ginibreFrameClippingBox ε),
    ← withDensity_indicator (measurableSet_ginibreFrameClippingBox ε)]
  change (∫⁻ x,F (e x) ∂Q.withDensity w₀)≤_
  have hFE : Measurable (fun x ↦ F (e x)) := hF.comp e.measurable
  rw [lintegral_withDensity_eq_lintegral_mul Q hw hFE]
  have hPt (x : GinibreHermitianComponent (k+1)→RingIncrements (l+1)) :
      w₀ x*F (e x)≤(w₀ x)^2+(F (e x))^2 := by
    rcases le_total (w₀ x) (F (e x)) with h|h
    · exact ((mul_le_mul' h le_rfl).trans_eq (by rw [pow_two])).trans le_add_self
    · exact ((mul_le_mul' le_rfl h).trans_eq (by rw [pow_two])).trans le_self_add
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_add_left (hw.pow_const 2)]
  apply add_le_add
  · have hPoint : (fun x ↦ (w₀ x)^2)=(ginibreFrameClippingBox ε).indicator
        (fun x ↦ ENNReal.ofReal (Real.exp (-2*(W:ℝ)*ginibreFrameExactClosedRemainder q x))) := by
      funext x
      by_cases hx : x∈ginibreFrameClippingBox ε
      · unfold w₀ crossoverBulkPositiveClippedLikelihood
        rw [indicator_of_mem hx,indicator_of_mem hx,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      · unfold w₀ crossoverBulkPositiveClippedLikelihood
        rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_pow (by decide : (2:ℕ)≠0)]
    rw [hPoint,lintegral_indicator (measurableSet_ginibreFrameClippingBox ε)]
    exact hL hl hq hBulk (by exact_mod_cast hW) hε hε' hRatio
  · have hPoint (x : GinibreHermitianComponent (k+1)→RingIncrements (l+1)) :
        (F (e x))^2=ENNReal.ofReal (Real.exp
          ((2*A)*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x))) := by
      change (ENNReal.ofReal (Real.exp (A*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x))))^2=_
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      push_cast
      rw [mul_assoc]
    simpa only [hPoint] using hEnergy hW₀ hRatio hq hBulk

end NHBandPoisson
