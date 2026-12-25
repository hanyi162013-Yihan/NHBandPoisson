module

public import NHBandPoisson.SpectralProfileBound
public import NHBandPoisson.ProfileMassSplitting
public import NHBandPoisson.Disintegration
public import NHBandPoisson.DensityNormalization

/-! A Markov version of the conditional profile law at prescribed bulk points. -/

@[expose] public section

open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem pinnedProfilePartition_pos (m n : ℕ) (hn : 3 ≤ n + 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    0 < pinnedProfilePartition m n z := by
  let G (x : Fin n → ℝ) := logProfileWeightWidth m n (z, x)
  have hm : Measurable G := (measurable_logProfileWeightWidth m n).comp (measurable_const.prodMk measurable_id)
  have hp (x : Fin n → ℝ) : 0 < G x := by
    unfold G
    rw [logProfileWeightWidth_eq_density]
    apply pos_iff_ne_zero.mpr
    apply mul_ne_zero
    · unfold profileSpectralWeightWidth
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    · exact (ENNReal.ofReal_pos.mpr (alignedProfileDensity_pos hn _ z hz x)).ne'
  have hS : Function.support G = Set.univ := by
    ext x
    exact iff_of_true (hp x).ne' (Set.mem_univ _)
  change 0 < ∫⁻ x, G x
  rw [lintegral_pos_iff_support hm, hS]
  exact pos_iff_ne_zero.mpr (NeZero.ne _)

/-- Normalize the profile slice. The point mass is a version on the set
where the spectral marginal weight vanishes. -/
noncomputable def pinnedLogProfileLaw (m n : ℕ) (z : ℂ) : Measure (Fin n → ℝ) :=
  normalizedDensityMeasure volume (logProfileWeightWidth m n) 0 z

theorem isProbabilityMeasure_pinnedLogProfileLaw (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) :
    IsProbabilityMeasure (pinnedLogProfileLaw m n z) :=
  isProbabilityMeasure_normalizedDensityMeasure _ (pinnedProfilePartition_ne_top m n hn z)

theorem measurable_pinnedLogProfileLaw (m n : ℕ) : Measurable (pinnedLogProfileLaw m n) :=
  measurable_normalizedDensityMeasure (measurable_logProfileWeightWidth m n) _

/-- The regular conditional profile kernel supplied by Kac--Rice. -/
noncomputable def pinnedLogProfileKernel (m n : ℕ) : Kernel ℂ (Fin n → ℝ) :=
  ⟨pinnedLogProfileLaw m n, measurable_pinnedLogProfileLaw m n⟩

theorem isMarkovKernel_pinnedLogProfileKernel (m n : ℕ) (hn : 4 ≤ n + 1) :
    IsMarkovKernel (pinnedLogProfileKernel m n) :=
  ⟨isProbabilityMeasure_pinnedLogProfileLaw m n hn⟩

theorem lintegral_logProfileWeight_eq_partition_mul (m n : ℕ) (hn : 4 ≤ n + 1)
    (z : ℂ) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, logProfileWeightWidth m n (z, x) * F x) =
      pinnedProfilePartition m n z * ∫⁻ x, F x ∂pinnedLogProfileLaw m n z :=
  lintegral_density_eq_partition_mul _ (measurable_logProfileWeightWidth m n)
    (pinnedProfilePartition_ne_top m n hn z) hF

/-- Disintegration of the actual marked intensity through the pointwise
profile kernel and its explicit spectral marginal. -/
theorem lintegral_countingMeasure_pinnedLogProfileKernel (m n : ℕ) (hn : 4 ≤ n + 1)
    {F : ℂ × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (p.1, markedLogMassProfile p.2) ∂rightEigenpairCountingMeasure (m + 1) (n + 1)) =
      pinnedChartMassConstantWidth m n * ∫⁻ z : ℂ, pinnedProfilePartition m n z *
        ∫⁻ x, F (z, x) ∂pinnedLogProfileKernel m n z := by
  rw [lintegral_countingMeasure_logMassDensity_width m n hn hF]
  congr 1
  apply lintegral_congr
  intro z
  exact lintegral_logProfileWeight_eq_partition_mul m n hn z (hF.comp (measurable_const.prodMk measurable_id))

theorem lintegral_pinnedLogProfileLaw_bulk (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂pinnedLogProfileLaw m n z) =
      ((pinnedProfilePartition m n z)⁻¹ * profileSpectralWeightWidth m n z) *
        ∫⁻ x, ENNReal.ofReal (alignedProfileDensity (0 : Fin (m + 1)) z x) * F x := by
  classical
  have h := (pinnedProfilePartition_pos m n hn z hz).ne'
  rw [pinnedLogProfileLaw, lintegral_normalizedDensityMeasure _ (measurable_logProfileWeightWidth m n) h hF]
  change (pinnedProfilePartition m n z)⁻¹ * (∫⁻ x, logProfileWeightWidth m n (z,x) * F x) = _
  simp_rw [logProfileWeightWidth_eq_density, mul_assoc]
  have hG : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (alignedProfileDensity (0 : Fin (m + 1)) z x) * F x) :=
    (ENNReal.measurable_ofReal.comp (measurable_alignedProfileDensity hn _ z hz)).mul hF
  rw [lintegral_const_mul _ hG]

theorem pinnedLogProfileLaw_mass_splitting (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (h : Fin (n + 1) → ℝ)
    (A B H : Finset (Fin (n + 1))) (hA : A ⊆ H) (hB : B ⊆ H) (hAB : Disjoint A B)
    (h₀ : ∀ i ∈ A, h i = 0) (h₁ : ∀ i ∈ B, h i = 1) (hC : ∀ i ∈ Hᶜ, h i = 0)
    {K : ℝ} (hK : 0 < K)
    (henergy : (84 * ((m + 1 : ℕ) : ℝ)) * ∑ i, (h (finRotate (n + 1) i) - h i) ^ 2 ≤ K) :
    (∫⁻ x, ENNReal.ofReal (normalizedProfileShare x A * normalizedProfileShare x B)
      ∂pinnedLogProfileLaw m n z) ≤ (ENNReal.ofReal (Real.sqrt (Real.pi / (K / 2))))⁻¹ *
      ∫⁻ x, ENNReal.ofReal (normalizedProfileShare x H) ∂pinnedLogProfileLaw m n z := by
  have hF : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (normalizedProfileShare x A * normalizedProfileShare x B)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_normalizedProfileShare A).mul (continuous_normalizedProfileShare B)).measurable
  have hH : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (normalizedProfileShare x H)) :=
    ENNReal.measurable_ofReal.comp (continuous_normalizedProfileShare H).measurable
  rw [lintegral_pinnedLogProfileLaw_bulk m n hn z hz hF, lintegral_pinnedLogProfileLaw_bulk m n hn z hz hH,
    mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  simpa only [mul_comm (ENNReal.ofReal (normalizedProfileShare _ A * normalizedProfileShare _ B))] using
    alignedProfileDensity_mass_splitting hn (0 : Fin (m + 1)) z hz h A B H hA hB hAB h₀ h₁ hC hK henergy

end NHBandPoisson
