module

public import NHBandPoisson.GinibreRankOneRetainedMassMark
public import NHBandPoisson.GinibreFramePhysicalJacobianMoments
public import NHBandPoisson.GinibreSimplexAnchoredField

/-! On the retained chart the rank-one Gram mass mark has the
wide-band scale in every fixed power. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

open GinibreFrameBulkParameters

set_option maxHeartbeats 5600000 in
theorem exists_ginibreRankOneRetainedMassMark_moment {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞),0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {l W : ℕ},3≤l+1 → W₀≤W → 0<W →
      ∀ {q ε : ℝ},0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
      let B := ginibreNormalizeSchurMassField ∘ anchoredConeField ∘
        (ginibreFrameClosedAnchoredReadout (k:=0) (n:=l))
      (∫⁻ x in ginibreFrameClippingBox (k:=0) (n:=l) ε,
        ENNReal.ofReal ((ginibreRankOneGramMassDeviation (B x))^m)
          ∂ginibreFrameNormalizedTrueTangentMeasure 0 l W q)≤
        C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m) := by
  let G (n : ℕ) (x : GinibreHermitianComponent 1→RingIncrements (n+1)) :=
    ginibreRankOneGramMassDeviation (ginibreNormalizeSchurMassField
      (anchoredConeField (ginibreFrameClosedAnchoredReadout x)))
  have hG (n : ℕ) : Measurable (G n) :=
    measurable_ginibreRankOneGramMassDeviation.comp (measurable_ginibreNormalizeSchurMassField.comp
      (measurable_anchoredSchurConeField.comp measurable_ginibreFrameClosedAnchoredReadout))
  let μ := tangentLaw (δ:=δ) 1
  let A (p : GinibreFrameBulkParameters δ) (x : TangentSamples 1 p) :=
    ginibreFrameNormalizedPrefixDeviation p x
  have hA : UniformPowerIntegralBounds μ A := uniformPowerIntegralBounds_ginibreFrameNormalizedPrefixDeviation hδ hδ' 1
  have h₁ : UniformPowerIntegralBounds μ (fun _ _ ↦ (1:ℝ)) := .const 1
  have h₃₂ : UniformPowerIntegralBounds μ (fun _ _ ↦ (32:ℝ)) := .const 32
  have hPoly := (h₃₂.mul hA).mul ((h₁.add hA).pow 4)
  have hGauss : UniformPowerIntegralBounds μ (fun p x ↦ G p.sitesMinusOne x/p.scale) := by
    apply hPoly.mono (fun p ↦ (hG p.sitesMinusOne).div_const p.scale)
    intro p x
    let d := ginibreFrameActualPrefixDeviation x
    have hD : 0≤d := ginibreFrameActualPrefixDeviation_nonneg x
    have hA₀ : 0≤A p x := ginibreFrameNormalizedPrefixDeviation_nonneg p x
    have hEq : d=p.scale*A p x := by
      unfold d A ginibreFrameNormalizedPrefixDeviation
      field_simp [p.scale_pos.ne']
    have hSmall : d≤A p x := by
      rw [hEq]
      exact mul_le_of_le_one_left hA₀ p.scale_le_one
    have hg : 0≤G p.sitesMinusOne x := norm_nonneg _
    rw [abs_of_nonneg (div_nonneg hg p.scale_pos.le),abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ p.scale_pos).mpr
    calc
      _ ≤ 32*d*(1+d)^4 := ginibreRankOneGramMassDeviation_le_prefix x
      _ ≤ 32*d*(1+A p x)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hSmall 1) _) (by positivity)
      _ = _ := by rw [hEq]; ring
  obtain ⟨W₀,ε₀,η,C,hε,hη,hC,H⟩ := exists_ginibreFrameRetained_scaled_moment hδ hδ' 0 G hG hGauss m
  refine ⟨W₀,ε₀,η,C,hε,hη,hC,?_⟩
  intro l W hL hWidth hW q ε hq hBulk hε₀ hCut hh B
  have h := H hL hWidth hW hq hBulk hε₀ hCut hh
  have hAbs (x : GinibreHermitianComponent 1→RingIncrements (l+1)) : |G l x|=G l x :=
    abs_of_nonneg (norm_nonneg _)
  simp_rw [hAbs] at h
  exact h

end NHBandPoisson
