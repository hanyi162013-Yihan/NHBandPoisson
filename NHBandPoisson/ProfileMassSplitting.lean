module

public import NHBandPoisson.ProfileDirectionalCurvature
public import NHBandPoisson.DirectionalAveraging
public import NHBandPoisson.MassSplitLineIntegral

/-! The actual profile law satisfies the mass-splitting inequality. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

/-- Normalize the log-mass chart to the mass of a set of blocks. -/
noncomputable def normalizedProfileShare (x : Fin n → ℝ) (S : Finset (Fin (n + 1))) : ℝ :=
  (∑ i ∈ S, pinnedProfileMass x i) / ∑ i, pinnedProfileMass x i

theorem normalizedProfileShare_nonneg (x : Fin n → ℝ) (S : Finset (Fin (n + 1))) :
    0 ≤ normalizedProfileShare x S :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ (pinnedProfileMass_pos x i).le)
    (Finset.sum_nonneg fun i _ ↦ (pinnedProfileMass_pos x i).le)

theorem continuous_normalizedProfileShare (S : Finset (Fin (n + 1))) :
    Continuous (fun x : Fin n → ℝ ↦ normalizedProfileShare x S) := by
  unfold normalizedProfileShare
  have ht (i : Fin (n + 1)) : Continuous (fun x : Fin n → ℝ ↦ pinnedProfileMass x i) :=
    (continuous_apply i).comp continuous_pinnedProfileMass
  apply (continuous_finsetSum _ fun i _ ↦ ht i).div (continuous_finsetSum _ fun i _ ↦ ht i)
  exact fun x ↦ (Finset.sum_pos (fun i _ ↦ pinnedProfileMass_pos x i) Finset.univ_nonempty).ne'

/-- Pin a full profile direction by subtracting its first value. -/
def pinnedProfileDirection (h : Fin (n + 1) → ℝ) : Fin n → ℝ := fun j ↦ h j.succ - h 0

theorem pinnedRealProfile_add_smul_direction (x : Fin n → ℝ) (h : Fin (n + 1) → ℝ)
    (t : ℝ) (i : Fin (n + 1)) :
    pinnedRealProfile (x + t • pinnedProfileDirection h) i = pinnedRealProfile x i + t * (h i - h 0) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [pinnedRealProfile]
  · rfl

theorem pinnedRealProfile_direction (h : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    pinnedRealProfile (pinnedProfileDirection h) i = h i - h 0 := by
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  simp [pinnedRealProfile]

theorem pinnedIncrementEquiv_direction_val (h : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (pinnedIncrementEquiv n (pinnedProfileDirection h)).val i =
      h (finRotate (n + 1) i) - h i := by
  rw [pinnedIncrementEquiv_val, logMassIncrements, pinnedRealProfile_direction, pinnedRealProfile_direction]
  ring

theorem normalizedProfileShare_add_direction (x : Fin n → ℝ) (h : Fin (n + 1) → ℝ)
    (t : ℝ) (S : Finset (Fin (n + 1))) :
    normalizedProfileShare (x + t • pinnedProfileDirection h) S =
      lineMassShare (pinnedProfileMass x) h t S := by
  have hm (i : Fin (n + 1)) : pinnedProfileMass (x + t • pinnedProfileDirection h) i =
      Real.exp (-(t * h 0)) * lineMass (pinnedProfileMass x) h t i := by
    simp only [pinnedProfileMass_eq_exp, pinnedRealProfile_add_smul_direction, lineMass, ← Real.exp_add]
    congr 1
    ring
  simp only [normalizedProfileShare, hm, ← Finset.mul_sum, lineMassShare]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem lintegral_profileShare_sub_direction_le (x : Fin n → ℝ) (h : Fin (n + 1) → ℝ)
    (A B H : Finset (Fin (n + 1))) (hA : A ⊆ H) (hB : B ⊆ H) (hAB : Disjoint A B)
    (h₀ : ∀ i ∈ A, h i = 0) (h₁ : ∀ i ∈ B, h i = 1) (hC : ∀ i ∈ Hᶜ, h i = 0) :
    (∫⁻ t : ℝ, ENNReal.ofReal
      (normalizedProfileShare (x - t • pinnedProfileDirection h) A *
       normalizedProfileShare (x - t • pinnedProfileDirection h) B)) ≤
      ENNReal.ofReal (normalizedProfileShare x H) := by
  let f (t : ℝ) := ENNReal.ofReal
    (normalizedProfileShare (x + t • pinnedProfileDirection h) A *
     normalizedProfileShare (x + t • pinnedProfileDirection h) B)
  have hg : Continuous (fun t : ℝ ↦ x + t • pinnedProfileDirection h) := by fun_prop
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (((continuous_normalizedProfileShare A).comp hg).mul ((continuous_normalizedProfileShare B).comp hg)).measurable
  change (∫⁻ t : ℝ, ENNReal.ofReal (_ * _)) ≤ _
  simp only [sub_eq_add_neg, ← neg_smul]
  change (∫⁻ t : ℝ, f (-t)) ≤ _
  rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hf]
  simp only [f, normalizedProfileShare_add_direction]
  have h := lintegral_lineMassShare_mul_le (pinnedProfileMass x) h
    (fun i ↦ (pinnedProfileMass_pos x i).le)
    (Finset.sum_pos (fun i _ ↦ pinnedProfileMass_pos x i) Finset.univ_nonempty)
    A B H hA hB hAB h₀ h₁ hC
  simpa only [lineMassShare_zero, normalizedProfileShare] using h

/-- Curvature and the deterministic split give the weighted block-mass
estimate on any groups admitting the given cutoff. -/
theorem alignedProfileDensity_mass_splitting (hn : 3 ≤ n + 1)
    (a : Fin W) (z : ℂ) (hz : ‖z‖ ≤ 1) (h : Fin (n + 1) → ℝ)
    (A B H : Finset (Fin (n + 1))) (hA : A ⊆ H) (hB : B ⊆ H) (hAB : Disjoint A B)
    (h₀ : ∀ i ∈ A, h i = 0) (h₁ : ∀ i ∈ B, h i = 1) (hC : ∀ i ∈ Hᶜ, h i = 0)
    {K : ℝ} (hK : 0 < K)
    (henergy : (84 * (W : ℝ)) * ∑ i, (h (finRotate (n + 1) i) - h i) ^ 2 ≤ K) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (normalizedProfileShare x A * normalizedProfileShare x B) *
      ENNReal.ofReal (alignedProfileDensity a z x)) ≤
      (ENNReal.ofReal (Real.sqrt (Real.pi / (K / 2))))⁻¹ *
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (alignedProfileDensity a z x) *
          ENNReal.ofReal (normalizedProfileShare x H) := by
  let d := pinnedProfileDirection h
  let ρ (x : Fin n → ℝ) := ENNReal.ofReal (alignedProfileDensity a z x)
  let f (x : Fin n → ℝ) := ENNReal.ofReal (normalizedProfileShare x A * normalizedProfileShare x B)
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp (measurable_alignedProfileDensity hn a z hz)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((continuous_normalizedProfileShare A).mul (continuous_normalizedProfileShare B)).measurable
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
  · exact fun x ↦ lintegral_profileShare_sub_direction_le x h A B H hA hB hAB h₀ h₁ hC

end NHBandPoisson
