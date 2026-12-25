module

public import NHBandPoisson.CrossoverHierarchicalFrameSiteMoments
public import NHBandPoisson.CrossoverFrameSiteNormMoments
public import NHBandPoisson.GinibreFrameQuadraticLawIdentification
public import NHBandPoisson.GinibreFrameTransferDensityMoments

/-! Uniform higher moments of the hierarchical proposal and of its
return-density weight give uniform fifth moments under the actual
unnormalized closed quadratic frame measure. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

private theorem ennreal_mul_le_sum_squares (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rw [pow_two, pow_two]
  rcases le_total a b with hab | hab
  · exact (mul_le_mul' hab (le_refl b)).trans (le_add_of_nonneg_left bot_le)
  · exact (mul_le_mul' (le_refl a) hab).trans (le_add_of_nonneg_right bot_le)

set_option maxHeartbeats 14000000 in
theorem exists_lintegral_crossoverQuadraticClosedFramePairFifth_le
    {δ H : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (n : ℕ) {q W : ℝ}
      (hq : 0 ≤ q) (hBulk : q ≤ 1 - δ) (hW : 0 < W) (hH : (n + 1 : ℝ) / W ≤ H)
      (i j : Fin (n + 1)),
        ∫⁻ u, ENNReal.ofReal (‖Real.sqrt W • (ginibreFrameClosedTangentField u i,
          ginibreFrameClosedTangentField u j)‖ ^ 5)
          ∂ginibreFrameQuadraticTangentMeasure k n q W ≤ C := by
  obtain ⟨C, hC, hSite⟩ := exists_lintegral_crossoverHierarchicalFrameSitePowerSum_le hδ hδ' (k + 1) 10
  obtain ⟨D, hD, hDensity⟩ :=
    exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le (H := H) hδ hδ' (k + 1) 2
  let B := ENNReal.ofReal ((2 : ℝ) ^ 10)
  refine ⟨D + B * (C + C), ENNReal.add_ne_top.mpr
    ⟨hD, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hC, hC⟩)⟩, ?_⟩
  intro n q W hq hBulk hW hH i j
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  let μ := ginibreFrameHierarchicalLaw n q W hK (k + 1)
  let d := ginibreFrameHierarchicalDensity n q W (k + 1)
  let s := Real.sqrt W
  let F := Fin n → HermitianMatrixCoordinates (k + 1)
  let A (x : F) := ‖s • (ginibreFrameCloseCoordinates x i, ginibreFrameCloseCoordinates x j)‖
  let f (x : F) := ENNReal.ofReal (A x ^ 5)
  let g (a : Fin (n + 1)) (x : F) :=
    ENNReal.ofReal (crossoverFrameSitePowerSum s 10 (ginibreFrameCloseCoordinates x a))
  have hA : Measurable A := by
    have hc (a : Fin (n + 1)) := (measurable_pi_apply a).comp
      (measurable_ginibreFrameCloseCoordinates (k := k + 1) (n := n))
    have hNorm : Continuous (fun p : HermitianMatrixCoordinates (k + 1) ×
        HermitianMatrixCoordinates (k + 1) ↦ ‖s • p‖) := by
      simp only [norm_smul]
      exact continuous_const.mul continuous_norm
    exact hNorm.measurable.comp ((hc i).prodMk (hc j))
  have hf : Measurable f := (hA.pow_const 5).ennreal_ofReal
  have hg (a : Fin (n + 1)) : Measurable (g a) :=
    ((measurable_crossoverFrameSitePowerSum s 10).comp
      ((measurable_pi_apply a).comp measurable_ginibreFrameCloseCoordinates)).ennreal_ofReal
  have hd : Measurable d := measurable_ginibreFrameHierarchicalDensity q W _
  have hZ : (∫⁻ x, (f x) ^ 2 ∂μ) ≤ B * (C + C) := by
    calc
      _ ≤ ∫⁻ x, B * (g i x + g j x) ∂μ := by
        apply lintegral_mono
        intro x
        have hN := norm_crossoverFramePair_pow_le (ginibreFrameCloseCoordinates x i)
          (ginibreFrameCloseCoordinates x j) s (by decide : 0 < 10)
        change ENNReal.ofReal (A x ^ 5) ^ 2 ≤ B * (g i x + g j x)
        rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul]
        have hSum : B * (g i x + g j x) =
            ENNReal.ofReal ((2 : ℝ) ^ 10 * (crossoverFrameSitePowerSum s 10 (ginibreFrameCloseCoordinates x i)
              + crossoverFrameSitePowerSum s 10 (ginibreFrameCloseCoordinates x j))) := by
          unfold B g
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
            (crossoverFrameSitePowerSum_nonneg _ _ _) (crossoverFrameSitePowerSum_nonneg _ _ _)]
        rw [hSum]
        exact ENNReal.ofReal_le_ofReal hN
      _ ≤ _ := by
        have hSum : Measurable (fun x ↦ g i x + g j x) := (hg i).add (hg j)
        rw [lintegral_const_mul _ hSum, lintegral_add_left (hg i)]
        exact mul_le_mul' le_rfl (add_le_add (hSite n hq hBulk hW i) (hSite n hq hBulk hW j))
  change (∫⁻ u, f (ginibreFrameQuadraticReadout u) ∂ginibreFrameQuadraticTangentMeasure k n q W) ≤ _
  rw [← lintegral_map hf measurable_ginibreFrameQuadraticReadout,
    map_ginibreFrameQuadraticTangentMeasure_eq_hierarchical hq hδ hδ' hBulk hW,
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  calc
    _ ≤ ∫⁻ x, (d x) ^ 2 + (f x) ^ 2 ∂μ :=
      lintegral_mono fun x ↦ ennreal_mul_le_sum_squares (d x) (f x)
    _ ≤ _ := by
      rw [lintegral_add_left (hd.pow_const 2)]
      exact add_le_add (hDensity hq hBulk hW hH) hZ

end NHBandPoisson
