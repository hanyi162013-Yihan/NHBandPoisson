module

public import NHBandPoisson.OpenProfileDirectionalCurvature
public import NHBandPoisson.ThresholdProfileSplitting

/-! Threshold splitting for log masses of the ordinary path. The bound uses the
path increments at both endpoints and incurs only a logarithm of the threshold. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {n : ℕ} {u : ℝ}

/-- Curvature and the deterministic split give the weighted block-mass
estimate on any groups admitting the given cutoff. -/
theorem openProfileDensity_threshold_splitting (hu : 0 < u) (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) (h : Fin (n + 1) → ℝ)
    (A B H : Finset (Fin (n + 1))) (hA : A ⊆ H) (hB : B ⊆ H) (hAB : Disjoint A B)
    (h₀ : ∀ i ∈ A, h i = 0) (h₁ : ∀ i ∈ B, h i = 1) (hC : ∀ i ∈ Hᶜ, h i = 0)
    {K : ℝ} (hK : 0 < K)
    (henergy : (84 * ((k+1:ℕ):ℝ)) * ∑ e : Fin n, (h e.succ-h e.castSucc)^2 ≤ K) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (thresholdShare u (normalizedProfileShare x A) (normalizedProfileShare x B)) *
      ENNReal.ofReal (openProfileDensity k z x)) ≤
      (ENNReal.ofReal (Real.sqrt (Real.pi / (K / 2))))⁻¹ *
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (openProfileDensity k z x) *
          (ENNReal.ofReal (Real.log (1/u)) * ENNReal.ofReal (normalizedProfileShare x H)) := by
  let d := pinnedProfileDirection h
  let ρ (x : Fin n → ℝ) := ENNReal.ofReal (openProfileDensity k z x)
  let f (x : Fin n → ℝ) := ENNReal.ofReal (thresholdShare u (normalizedProfileShare x A) (normalizedProfileShare x B))
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp (measurable_openProfileDensity k n z)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_thresholdShare u (continuous_normalizedProfileShare A).measurable
      (continuous_normalizedProfileShare B).measurable)
  apply lintegral_mul_le_of_directional_averaging volume d hρ hf
  · intro x
    let U (t : ℝ) := openProfilePotential k z (x + t • d)
    have hU : Measurable U := by
      have hPot : Measurable (openProfilePotential (n := n) k z) :=
        (Real.measurable_log.comp (measurable_openProfileDensity k n z)).neg
      exact hPot.comp (show Continuous (fun t : ℝ ↦ x + t • d) by fun_prop).measurable
    have hEdge (t : ℝ) (e : Fin n) :
        pinnedRealProfile (t • d) e.succ - pinnedRealProfile (t • d) e.castSucc =
          t * (h e.succ - h e.castSucc) := by
      have hfull (j : Fin (n+1)) : pinnedRealProfile (t • d) j=t*(h j-h 0) := by
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · simp [pinnedRealProfile]
        · rfl
      rw [hfull,hfull]
      ring
    have hquad (t : ℝ) : U t + U (-t) ≤ 2 * U 0 + K * t ^ 2 := by
      have hc := openProfilePotential_symmetric_upper k z hz x (t • d)
      simp only [hEdge, mul_pow, ← Finset.mul_sum, ← mul_assoc] at hc
      have he : (84 * ((k+1:ℕ):ℝ)) * t ^ 2 * (∑ e : Fin n, (h e.succ-h e.castSucc)^2) ≤ K * t ^ 2 := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right henergy (sq_nonneg _)
      calc
        _ ≤ 2 * U 0 + (84 * ((k+1:ℕ):ℝ)) * t ^ 2 * (∑ e : Fin n, (h e.succ-h e.castSucc)^2) := by
          simpa only [U, neg_smul, ← sub_eq_add_neg, zero_smul, add_zero] using hc
        _ ≤ _ := by gcongr
    have hEq (t : ℝ) : ENNReal.ofReal (Real.exp (-U t)) = ρ (x + t • d) := by
      simp only [U, openProfilePotential, neg_neg, Real.exp_log (openProfileDensity_pos k z hz _), ρ]
    have hb := density_le_lintegral_of_symmetric_quadratic U hU hK hquad
    simp only [hEq, zero_smul, add_zero] at hb
    exact hb
  · exact fun x ↦ lintegral_threshold_sub_direction_le hu x h A B H hA hB hAB h₀ h₁ hC

theorem openPinnedLogProfileLaw_threshold_splitting (hu : 0 < u) (k : ℕ)
    (z : ℂ) (hz : ‖z‖≤1) (h : Fin (n+1) → ℝ)
    (A B H : Finset (Fin (n+1))) (hA : A⊆H) (hB : B⊆H) (hAB : Disjoint A B)
    (h₀ : ∀ i∈A,h i=0) (h₁ : ∀ i∈B,h i=1) (hC : ∀ i∈Hᶜ,h i=0)
    {K : ℝ} (hK : 0<K)
    (henergy : (84*((k+1:ℕ):ℝ))*∑ e : Fin n,(h e.succ-h e.castSucc)^2≤K) :
    (∫⁻ x,ENNReal.ofReal (thresholdShare u (normalizedProfileShare x A) (normalizedProfileShare x B))
      ∂openPinnedLogProfileLaw k n z) ≤
      (ENNReal.ofReal (Real.sqrt (Real.pi/(K/2))))⁻¹ *
        (ENNReal.ofReal (Real.log (1/u)) * ∫⁻ x,ENNReal.ofReal (normalizedProfileShare x H) ∂openPinnedLogProfileLaw k n z) := by
  let F (x : Fin n → ℝ) := ENNReal.ofReal (thresholdShare u (normalizedProfileShare x A) (normalizedProfileShare x B))
  let logLoss := ENNReal.ofReal (Real.log (1/u))
  let G (x : Fin n → ℝ) := logLoss * ENNReal.ofReal (normalizedProfileShare x H)
  let ρ (x : Fin n → ℝ) := ENNReal.ofReal (openProfileDensity k z x)
  let C := ENNReal.ofReal (openFullActionConstant (k+1) (n+1) z)
  let P := openPinnedProfilePartition k n z
  let c := (ENNReal.ofReal (Real.sqrt (Real.pi/(K/2))))⁻¹
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (measurable_thresholdShare u (continuous_normalizedProfileShare A).measurable
      (continuous_normalizedProfileShare B).measurable)
  have hG : Measurable G := measurable_const.mul
    (ENNReal.measurable_ofReal.comp (continuous_normalizedProfileShare H).measurable)
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp (measurable_openProfileDensity k n z)
  have hL := lintegral_openLogProfileWeight_eq_partition_mul k n z hF
  have hR := lintegral_openLogProfileWeight_eq_partition_mul k n z hG
  simp_rw [openRightUnmarkedLogWeight_eq_density, mul_assoc] at hL hR
  have hρF : Measurable (fun x ↦ ρ x*F x) := hρ.mul hF
  have hρG : Measurable (fun x ↦ ρ x*G x) := hρ.mul hG
  change (∫⁻ x, C*(ρ x*F x))=P*(∫⁻ x,F x ∂openPinnedLogProfileLaw k n z) at hL
  change (∫⁻ x, C*(ρ x*G x))=P*(∫⁻ x,G x ∂openPinnedLogProfileLaw k n z) at hR
  rw [lintegral_const_mul _ hρF] at hL
  rw [lintegral_const_mul _ hρG] at hR
  have hb : (∫⁻ x,ρ x*F x) ≤ c * ∫⁻ x,ρ x*G x := by
    have hb := openProfileDensity_threshold_splitting hu k z hz h A B H hA hB hAB h₀ h₁ hC hK henergy
    change (∫⁻ x,F x*ρ x) ≤ c * ∫⁻ x,ρ x*G x at hb
    simpa only [mul_comm (F _)] using hb
  have hP := openPinnedProfilePartition_pos_ne_top k n z
  apply (ENNReal.mul_le_mul_iff_right hP.1.ne' hP.2).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change P*(∫⁻ x,F x ∂openPinnedLogProfileLaw k n z) ≤ P*(c*∫⁻ x,G x ∂openPinnedLogProfileLaw k n z)
  rw [mul_left_comm P c,← hL,← hR,mul_left_comm c C]
  exact mul_le_mul_of_nonneg_left hb zero_le

end NHBandPoisson
