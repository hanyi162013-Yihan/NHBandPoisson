module

public import NHBandPoisson.ThresholdLineMass
public import NHBandPoisson.PointwiseProfileLaw

/-! Threshold mass splitting under the actual pinned log-profile law. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W n : ℕ} {u : ℝ}

theorem lintegral_threshold_sub_direction_le (hu : 0 < u) (x : Fin n → ℝ) (h : Fin (n + 1) → ℝ)
    (A B H : Finset (Fin (n + 1))) (hA : A ⊆ H) (hB : B ⊆ H) (hAB : Disjoint A B)
    (h₀ : ∀ i ∈ A, h i = 0) (h₁ : ∀ i ∈ B, h i = 1) (hC : ∀ i ∈ Hᶜ, h i = 0) :
    (∫⁻ t : ℝ, ENNReal.ofReal
      (thresholdShare u (normalizedProfileShare (x - t • pinnedProfileDirection h) A) (normalizedProfileShare (x - t • pinnedProfileDirection h) B))) ≤
      ENNReal.ofReal (Real.log (1 / u)) * ENNReal.ofReal (normalizedProfileShare x H) := by
  let f (t : ℝ) := ENNReal.ofReal
    (thresholdShare u (normalizedProfileShare (x + t • pinnedProfileDirection h) A) (normalizedProfileShare (x + t • pinnedProfileDirection h) B))
  have hg : Continuous (fun t : ℝ ↦ x + t • pinnedProfileDirection h) := by fun_prop
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_thresholdShare u ((continuous_normalizedProfileShare A).comp hg).measurable
      ((continuous_normalizedProfileShare B).comp hg).measurable)
  change (∫⁻ t : ℝ, ENNReal.ofReal (thresholdShare u _ _)) ≤ _
  simp only [sub_eq_add_neg, ← neg_smul]
  change (∫⁻ t : ℝ, f (-t)) ≤ _
  rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hf]
  simp only [f, normalizedProfileShare_add_direction]
  have h := lintegral_lineMassShare_threshold_le hu (pinnedProfileMass x) h
    (fun i ↦ (pinnedProfileMass_pos x i).le)
    (Finset.sum_pos (fun i _ ↦ pinnedProfileMass_pos x i) Finset.univ_nonempty)
    A B H hA hB hAB h₀ h₁ hC
  simpa only [lineMassShare_zero, normalizedProfileShare] using h

/-- Curvature and the deterministic split give the weighted block-mass
estimate on any groups admitting the given cutoff. -/
theorem alignedProfileDensity_threshold_splitting (hu : 0 < u) (hn : 3 ≤ n + 1)
    (a : Fin W) (z : ℂ) (hz : ‖z‖ ≤ 1) (h : Fin (n + 1) → ℝ)
    (A B H : Finset (Fin (n + 1))) (hA : A ⊆ H) (hB : B ⊆ H) (hAB : Disjoint A B)
    (h₀ : ∀ i ∈ A, h i = 0) (h₁ : ∀ i ∈ B, h i = 1) (hC : ∀ i ∈ Hᶜ, h i = 0)
    {K : ℝ} (hK : 0 < K)
    (henergy : (84 * (W : ℝ)) * ∑ i, (h (finRotate (n + 1) i) - h i) ^ 2 ≤ K) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (thresholdShare u (normalizedProfileShare x A) (normalizedProfileShare x B)) *
      ENNReal.ofReal (alignedProfileDensity a z x)) ≤
      (ENNReal.ofReal (Real.sqrt (Real.pi / (K / 2))))⁻¹ *
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (alignedProfileDensity a z x) *
          (ENNReal.ofReal (Real.log (1 / u)) * ENNReal.ofReal (normalizedProfileShare x H)) := by
  let d := pinnedProfileDirection h
  let ρ (x : Fin n → ℝ) := ENNReal.ofReal (alignedProfileDensity a z x)
  let f (x : Fin n → ℝ) := ENNReal.ofReal (thresholdShare u (normalizedProfileShare x A) (normalizedProfileShare x B))
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp (measurable_alignedProfileDensity hn a z hz)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_thresholdShare u (continuous_normalizedProfileShare A).measurable
        (continuous_normalizedProfileShare B).measurable)
  apply lintegral_mul_le_of_directional_averaging volume d hρ hf
  · intro x
    let U (t : ℝ) := alignedProfilePotential a z (x + t • d)
    have hU : Measurable U := by
      have hPot : Measurable (alignedProfilePotential a z (n := n)) :=
        (Real.measurable_log.comp (measurable_alignedProfileDensity hn a z hz)).neg
      exact hPot.comp (show Continuous (fun t : ℝ ↦ x + t • d) by fun_prop).measurable
    have hEdge (t : ℝ) (i : Fin (n + 1)) :
        (pinnedIncrementEquiv n (t • d)).val i = t * (h (finRotate (n + 1) i) - h i) := by
      rw [map_smul]
      change t * (pinnedIncrementEquiv n d).val i = _
      rw [pinnedIncrementEquiv_direction_val]
    have hquad (t : ℝ) : U t + U (-t) ≤ 2 * U 0 + K * t ^ 2 := by
      have hc := alignedProfilePotential_symmetric_upper hn a z hz x (t • d)
      simp only [hEdge, mul_pow, ← Finset.mul_sum, ← mul_assoc] at hc
      have he : (84 * (W : ℝ)) * t ^ 2 * (∑ i, (h (finRotate (n + 1) i) - h i) ^ 2) ≤ K * t ^ 2 := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right henergy (sq_nonneg _)
      calc
        _ ≤ 2 * U 0 + (84 * (W : ℝ)) * t ^ 2 * (∑ i, (h (finRotate (n + 1) i) - h i) ^ 2) := by
          simpa only [U, neg_smul, ← sub_eq_add_neg, zero_smul, add_zero] using hc
        _ ≤ _ := by gcongr
    have hEq (t : ℝ) : ENNReal.ofReal (Real.exp (-U t)) = ρ (x + t • d) := by
      simp only [U, alignedProfilePotential, neg_neg, Real.exp_log (alignedProfileDensity_pos hn a z hz _), ρ]
    have hb := density_le_lintegral_of_symmetric_quadratic U hU hK hquad
    simp only [hEq, zero_smul, add_zero] at hb
    exact hb
  · exact fun x ↦ lintegral_threshold_sub_direction_le hu x h A B H hA hB hAB h₀ h₁ hC

/-- Equation (2.15) with the curvature constant from the original profile proof. -/
theorem pinnedLogProfileLaw_threshold_splitting (hu : 0 < u) (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (h : Fin (n + 1) → ℝ)
    (A B H : Finset (Fin (n + 1))) (hA : A ⊆ H) (hB : B ⊆ H) (hAB : Disjoint A B)
    (h₀ : ∀ i ∈ A, h i = 0) (h₁ : ∀ i ∈ B, h i = 1) (hC : ∀ i ∈ Hᶜ, h i = 0)
    {K : ℝ} (hK : 0 < K)
    (henergy : (84 * ((m + 1 : ℕ) : ℝ)) * ∑ i, (h (finRotate (n + 1) i) - h i) ^ 2 ≤ K) :
    (∫⁻ x, ENNReal.ofReal (thresholdShare u (normalizedProfileShare x A) (normalizedProfileShare x B))
      ∂pinnedLogProfileLaw m n z) ≤ (ENNReal.ofReal (Real.sqrt (Real.pi / (K / 2))))⁻¹ *
      (ENNReal.ofReal (Real.log (1 / u)) * ∫⁻ x, ENNReal.ofReal (normalizedProfileShare x H) ∂pinnedLogProfileLaw m n z) := by
  have hF : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (thresholdShare u (normalizedProfileShare x A) (normalizedProfileShare x B))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_thresholdShare u (continuous_normalizedProfileShare A).measurable
        (continuous_normalizedProfileShare B).measurable)
  have hH : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (normalizedProfileShare x H)) :=
    ENNReal.measurable_ofReal.comp (continuous_normalizedProfileShare H).measurable
  rw [lintegral_pinnedLogProfileLaw_bulk m n hn z hz hF, lintegral_pinnedLogProfileLaw_bulk m n hn z hz hH,
    mul_left_comm (ENNReal.ofReal (Real.log (1 / u))), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  have hsplit := alignedProfileDensity_threshold_splitting hu hn (0 : Fin (m + 1)) z hz h
    A B H hA hB hAB h₀ h₁ hC hK henergy
  simp_rw [mul_left_comm _ (ENNReal.ofReal (Real.log (1 / u)))] at hsplit
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsplit
  simpa only [mul_comm (ENNReal.ofReal (thresholdShare u (normalizedProfileShare _ A)
    (normalizedProfileShare _ B)))] using hsplit

end NHBandPoisson
