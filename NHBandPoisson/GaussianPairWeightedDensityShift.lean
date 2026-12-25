module

public import NHBandPoisson.GaussianPairSquaredNormDensityDerivative
public import NHBandPoisson.IndependentDensityShiftDerivative

/-! Averaging a weighted two-mode density against a continuous density
gives a differentiable shift. Its derivative accounts for the jump at zero. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Interval NNReal

namespace NHBandPoisson

theorem gaussianPairWeightedDensityShift_properties
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {ρ : ℝ → ℝ} (hY : Measurable Y) (hρ : Continuous ρ)
    (hTail : ∀ s t, (μ.map Y).real (Ioi s)-(μ.map Y).real (Ioi t) = ∫ u in s..t, ρ u)
    {B : ℝ} (hB : 0 ≤ B)
    (hConc : ∀ s ε : ℝ, 0 ≤ ε → μ.map Y (Ioc s (s+ε)) ≤ ENNReal.ofReal (B*ε))
    (v w : ℝ≥0) :
    let C := gaussianPairSquaredNormDensityBound v w
    let Q := gaussianPairRadialRateBound v w
    let U (j : ℕ) := C*Q^j
    let R := gaussianPairRadialDensityPower v w
    let J (j : ℕ) (t : ℝ) := ∫ f, gaussianPairSquaredNormDensityPower v w j (t-Y f) ∂μ
    ∀ j : ℕ, R j 0 ∈ Icc 0 (U j) ∧
      (∀ t, J j t ∈ Icc 0 (U j)) ∧
      (∀ s t, |J j s-J j t| ≤ (U (j+1)+U j*B)*|s-t|) ∧
      ∀ t, HasDerivAt (J j) (R j 0*ρ t-J (j+1) t) t := by
  intro C Q U R J j
  let g := gaussianPairSquaredNormDensityPower v w
  have hC : 0 ≤ C := by unfold C gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound; positivity
  have hQ : 0 ≤ Q := by unfold Q gaussianPairRadialRateBound; positivity
  have hU (j : ℕ) : 0 ≤ U j := by unfold U; positivity
  have hg (j : ℕ) : Measurable (g j) := measurable_gaussianPairSquaredNormDensityPower _ _ _
  have hgB (j : ℕ) (t : ℝ) : g j t ∈ Icc 0 (U j) := gaussianPairSquaredNormDensityPower_mem_Icc _ _ _ _
  have hR (j : ℕ) : R j 0 ∈ Icc 0 (U j) := by
    have he : g j 0 = R j 0 := indicator_of_mem (show (0:ℝ) ∈ Ici 0 from le_rfl) _
    rw [← he]
    exact hgB j 0
  have hJ (j : ℕ) : Measurable (J j) ∧ ∀ t, J j t ∈ Icc 0 (U j) :=
    measurable_and_bounds_integral_shift hY (hg j) (fun t ↦ (hgB j t).1) (fun t ↦ (hgB j t).2)
  refine ⟨hR j,(hJ j).2,?_,?_⟩
  · exact abs_integralShiftDensity_sub_le hY (hg j) (fun t ↦ (hgB j t).1) (fun t ↦ (hgB j t).2)
      (fun _ hneg ↦ gaussianPairSquaredNormDensityPower_eq_zero_of_neg hneg) (hU (j+1)) hB
      (fun _ _ hs ht ↦ abs_gaussianPairSquaredNormDensityPower_sub_le hs ht) hConc
  · intro t
    let H (x : ℝ) := R j (max x 0)-R j 0
    have hHL : LipschitzWith (U (j+1)).toNNReal H := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.coe_toNNReal _ (hU _),Real.dist_eq,Real.dist_eq]
      exact abs_gaussianPairRadialDensityPower_posPart_sub_le _ _ _ _ _
    have hHB (x : ℝ) : |H x| ≤ U j := by
      have he : g j (max x 0) = R j (max x 0) :=
        indicator_of_mem (show max x 0 ∈ Ici (0:ℝ) from le_max_right _ _) _
      unfold H
      rw [← he]
      exact abs_le.mpr ⟨by linarith [(hgB j (max x 0)).1,(hR j).2],
        by linarith [(hgB j (max x 0)).2,(hR j).1]⟩
    exact hasDerivAt_integral_shift_with_jump hY (gaussianPairSquaredNormDensityPower_eq_indicator_add_continuous _ _ _)
      hHL hHB (hg (j+1)) (fun _ hne ↦ hasDerivAt_gaussianPairRadialDensityPower_posPart j hne)
      (measure_map_singleton_eq_zero_of_interval_concentration hY hB hConc) hρ hTail t

end NHBandPoisson
