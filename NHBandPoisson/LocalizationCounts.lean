module

public import NHBandPoisson.TheoremOneTwo

/-! Expected counts of eigenlines that fail the localization conclusion. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem count_measure_prod_of_disintegration
    {μ : Measure (EigenpairMark W ℓ)} {κ : Kernel ℂ (BandMatrix W ℓ)} {g : ℂ → ℂ}
    {D : ℂ → ℝ≥0∞}
    (h : ∀ {F : EigenpairMark W ℓ → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F p ∂μ) = ∫⁻ z, D z * ∫⁻ P, F (g z,P) ∂κ (g z))
    {s : Set ℂ} {S : Set (BandMatrix W ℓ)} (hs : MeasurableSet s) (hS : MeasurableSet S) :
    μ (s ×ˢ S) = ∫⁻ z, (g ⁻¹' s).indicator (fun w ↦ D w * κ (g w) S) z := by
  classical
  let F : EigenpairMark W ℓ → ℝ≥0∞ := (s ×ˢ S).indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator (hs.prod hS)
  rw [← one_mul (μ (s ×ˢ S)), ← lintegral_indicator_const (hs.prod hS), h hF]
  apply lintegral_congr
  intro z
  by_cases hz : g z ∈ s
  · rw [Set.indicator_of_mem (show z ∈ g ⁻¹' s from hz)]
    have hEq (P : BandMatrix W ℓ) : F (g z,P) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) P := by
      unfold F
      by_cases hP : P ∈ S
      · rw [ Set.indicator_of_mem (show (g z,P) ∈ s ×ˢ S from ⟨hz,hP⟩), Set.indicator_of_mem hP]
      · rw [Set.indicator_of_notMem (fun hp ↦ hP hp.2), Set.indicator_of_notMem hP]
    simp_rw [hEq, lintegral_indicator_const hS, one_mul]
  · rw [Set.indicator_of_notMem (show z ∉ g ⁻¹' s from hz)]
    have hEq (P : BandMatrix W ℓ) : F (g z,P) = 0 :=
      Set.indicator_of_notMem (fun hp ↦ hz hp.1) _
    simp_rw [hEq, lintegral_zero, mul_zero]

theorem count_measure_prod_le_of_kernel_le
    {μ : Measure (EigenpairMark W ℓ)} {κ : Kernel ℂ (BandMatrix W ℓ)} [IsMarkovKernel κ]
    {g : ℂ → ℂ} {D : ℂ → ℝ≥0∞} (hg : Measurable g) (hDm : Measurable D)
    (h : ∀ {F : EigenpairMark W ℓ → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F p ∂μ) = ∫⁻ z, D z * ∫⁻ P, F (g z,P) ∂κ (g z))
    {s : Set ℂ} {S : Set (BandMatrix W ℓ)} (hs : MeasurableSet s) (hS : MeasurableSet S)
    {c : ℝ≥0∞} (hKernel : ∀ z ∈ s, κ z S ≤ c) :
    μ (s ×ˢ S) ≤ c * μ (s ×ˢ Set.univ) := by
  classical
  have hD : Measurable ((g ⁻¹' s).indicator (fun w ↦ D w * κ (g w) Set.univ)) := by
    simpa only [measure_univ, mul_one] using hDm.indicator (hg hs)
  rw [count_measure_prod_of_disintegration h hs hS,
    count_measure_prod_of_disintegration h hs MeasurableSet.univ, ← lintegral_const_mul _ hD]
  apply lintegral_mono
  intro z
  by_cases hz : g z ∈ s
  · simp only [Set.indicator_of_mem (show z ∈ g ⁻¹' s from hz), measure_univ, mul_one]
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hKernel (g z) hz) zero_le
  · simp only [Set.indicator_of_notMem (show z ∉ g ⁻¹' s from hz), mul_zero, le_refl]

theorem count_measure_prod_le_of_pointwise
    {μ : Measure (EigenpairMark W ℓ)} {κ : Kernel ℂ (BandMatrix W ℓ)} [IsMarkovKernel κ]
    {g : ℂ → ℂ} {D : ℂ → ℝ≥0∞} (hg : Measurable g) (hDm : Measurable D)
    (h : ∀ {F : EigenpairMark W ℓ → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F p ∂μ) = ∫⁻ z, D z * ∫⁻ P, F (g z,P) ∂κ (g z))
    {s : Set ℂ} {S : Set (BandMatrix W ℓ)} (hs : MeasurableSet s) (hS : MeasurableSet S)
    {ε : ℝ} (hε : ε < 1) (hgood : ∀ z ∈ s, ENNReal.ofReal (1 - ε) ≤ κ z S) :
    μ (s ×ˢ Sᶜ) ≤ ENNReal.ofReal ε * μ (s ×ˢ Set.univ) := by
  apply count_measure_prod_le_of_kernel_le hg hDm h hs hS.compl
  intro z hz
  rw [prob_compl_eq_one_sub hS]
  calc
    _ ≤ 1 - ENNReal.ofReal (1 - ε) := tsub_le_tsub_left (hgood z hz) 1
    _ = _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : 0 ≤ 1 - ε)]
      congr 1
      ring

/-- The right-eigenline failures in a Borel bulk subset have expected count
at most `ε` times the expected eigenvalue count in that subset. -/
theorem rightCountingMeasure_localizationFailure_le (m n : ℕ) (hn : 4 ≤ n + 1)
    {s : Set ℂ} (hs : MeasurableSet s) (hs₁ : ∀ z ∈ s, ‖z‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    rightEigenpairCountingMeasure (m + 1) (n + 1)
      (s ×ˢ (localizedLineMarks (m + 1) (n + 1) 800000009 ε)ᶜ) ≤
      ENNReal.ofReal ε * rightEigenpairCountingMeasure (m + 1) (n + 1) (s ×ˢ Set.univ) := by
  let : IsMarkovKernel (rightPointwiseEigenlineKernel m n) := isMarkovKernel_rightPointwiseEigenlineKernel m n hn
  exact count_measure_prod_le_of_pointwise (g := id) measurable_id
    (measurable_const.mul (measurable_pinnedProfilePartition m n))
    (lintegral_countingMeasure_rightPointwiseEigenlineKernel m n hn) hs
    (measurableSet_localizedLineMarks _ _ _ _) (by linarith)
    (fun z hz ↦ rightPointwiseEigenlineKernel_localized m n hn z (hs₁ z hz) hε hε₁)

/-- The same expected-count estimate holds for left eigenlines. -/
theorem leftCountingMeasure_localizationFailure_le (m n : ℕ) (hn : 4 ≤ n + 1)
    {s : Set ℂ} (hs : MeasurableSet s) (hs₁ : ∀ z ∈ s, ‖z‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    leftEigenpairCountingMeasure (m + 1) (n + 1)
      (s ×ˢ (localizedLineMarks (m + 1) (n + 1) 800000009 ε)ᶜ) ≤
      ENNReal.ofReal ε * leftEigenpairCountingMeasure (m + 1) (n + 1) (s ×ˢ Set.univ) := by
  let : IsMarkovKernel (leftPointwiseEigenlineKernel m n) := isMarkovKernel_leftPointwiseEigenlineKernel m n hn
  exact count_measure_prod_le_of_pointwise (g := Complex.conjCLE) Complex.conjCLE.continuous.measurable
    (measurable_const.mul (measurable_pinnedProfilePartition m n))
    (lintegral_countingMeasure_leftPointwiseEigenlineKernel m n hn) hs
    (measurableSet_localizedLineMarks _ _ _ _) (by linarith)
    (fun z hz ↦ rightPointwiseEigenlineKernel_localized m n hn (Complex.conjCLE z)
      (by simpa using hs₁ z hz) hε hε₁)

end NHBandPoisson
