module

public import NHBandPoisson.LocalizationCounts

/-! Uniform additive accuracy for a conditional probability transfers
to the corresponding expected marked counts in every subwindow. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

theorem abs_measureReal_prod_sub_mul_le_of_kernel_measureReal
    {μ : Measure (EigenpairMark W L)} [IsFiniteMeasure μ]
    {κ : Kernel ℂ (BandMatrix W L)} [IsMarkovKernel κ]
    {g : ℂ → ℂ} {D : ℂ → ℝ≥0∞} (hg : Measurable g) (hD : Measurable D)
    (h : ∀ {F : EigenpairMark W L → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F p ∂μ) = ∫⁻ z, D z * ∫⁻ P, F (g z, P) ∂κ (g z))
    {U : Set ℂ} {A : Set (BandMatrix W L)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    {p ε : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hε : 0 ≤ ε)
    (hBounds : ∀ z ∈ U, |(κ z).real A - p| ≤ ε) :
    |μ.real (U ×ˢ A) - p * μ.real (U ×ˢ univ)| ≤ ε * μ.real (U ×ˢ univ) := by
  have hUpper {T : Set (BandMatrix W L)} (hT : MeasurableSet T) {b : ℝ} (hb : 0 ≤ b)
      (hTBound : ∀ z ∈ U, (κ z).real T ≤ b) :
      μ.real (U ×ˢ T) ≤ b * μ.real (U ×ˢ univ) := by
    have hK (z : ℂ) (hz : z ∈ U) : κ z T ≤ ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (κ z) T)]
      exact ENNReal.ofReal_le_ofReal (hTBound z hz)
    have hE := count_measure_prod_le_of_kernel_le hg hD h hU hT hK
    have hN : ENNReal.ofReal b * μ (U ×ˢ univ) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] using
      ENNReal.toReal_mono hN hE
  have hAupper := hUpper hA (add_nonneg hp₀ hε) (fun z hz ↦ by
    linarith only [(abs_le.mp (hBounds z hz)).2])
  have hAcupper := hUpper hA.compl (add_nonneg (sub_nonneg.mpr hp₁) hε) (fun z hz ↦ by
    have hSum := measureReal_add_measureReal_compl (μ := κ z) hA
    rw [probReal_univ] at hSum
    linarith only [(abs_le.mp (hBounds z hz)).1, hSum])
  have hSplit : μ.real (U ×ˢ A) + μ.real (U ×ˢ Aᶜ) = μ.real (U ×ˢ univ) := by
    rw [← measureReal_union (disjoint_compl_right.set_prod_right U U) (hU.prod hA.compl),
      ← prod_union, union_compl_self]
  rw [abs_le]
  exact ⟨by linarith only [hAcupper, hSplit], by linarith only [hAupper]⟩

end NHBandPoisson

