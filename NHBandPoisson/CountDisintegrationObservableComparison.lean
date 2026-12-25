module

public import NHBandPoisson.CountDisintegrationProbabilityComparison

/-! Uniform conditional expectations of a nonnegative observable
transfer to expected eigenpair sums in every spectral subwindow. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

theorem lintegral_restrict_eigenpairMeasure_of_kernel
    {μ : Measure (EigenpairMark W L)} {κ : Kernel ℂ (BandMatrix W L)}
    {g : ℂ → ℂ} {D : ℂ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ {F : EigenpairMark W L → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F p ∂μ) = ∫⁻ z, D z * ∫⁻ P, F (g z,P) ∂κ (g z))
    {U : Set ℂ} (hU : MeasurableSet U) {G : BandMatrix W L → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p in U ×ˢ (univ : Set (BandMatrix W L)), G p.2 ∂μ) =
      ∫⁻ z in g ⁻¹' U, D z * ∫⁻ P, G P ∂κ (g z) := by
  let A := U ×ˢ (univ : Set (BandMatrix W L))
  let B := g ⁻¹' U
  have hA : MeasurableSet A := hU.prod MeasurableSet.univ
  have hB : MeasurableSet B := hg hU
  change (∫⁻ p in A, G p.2 ∂μ) = ∫⁻ z in B, D z * ∫⁻ P, G P ∂κ (g z)
  rw [← lintegral_indicator hA]
  change (∫⁻ p, A.indicator (G ∘ Prod.snd) p ∂μ) = _
  rw [h ((hG.comp measurable_snd).indicator hA),← lintegral_indicator hB]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ B
  · have he (P : BandMatrix W L) : A.indicator (G ∘ Prod.snd) (g z,P) = G P :=
      indicator_of_mem (show (g z,P) ∈ A from ⟨hz,mem_univ _⟩) _
    simp only [he,indicator_of_mem hz]
  · have he (P : BandMatrix W L) : A.indicator (G ∘ Prod.snd) (g z,P) = 0 :=
      indicator_of_notMem (fun h ↦ hz h.1) _
    simp only [he,indicator_of_notMem hz,lintegral_zero,mul_zero]

theorem ae_snd_restrict_eigenpairMeasure_of_kernel
    {μ : Measure (EigenpairMark W L)} {κ : Kernel ℂ (BandMatrix W L)}
    {g : ℂ → ℂ} {D : ℂ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ {F : EigenpairMark W L → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F p ∂μ) = ∫⁻ z, D z * ∫⁻ P, F (g z,P) ∂κ (g z))
    {U : Set ℂ} (hU : MeasurableSet U) {V : Set (BandMatrix W L)} (hV : MeasurableSet V)
    (hConditional : ∀ z ∈ U, ∀ᵐ P ∂κ z, P ∈ V) :
    ∀ᵐ p ∂μ.restrict (U ×ˢ (univ : Set (BandMatrix W L))), p.2 ∈ V := by
  let A := U ×ˢ (univ : Set (BandMatrix W L))
  let B := g ⁻¹' U
  let G := Vᶜ.indicator (1 : BandMatrix W L → ℝ≥0∞)
  have hG : Measurable G := measurable_const.indicator hV.compl
  have hZero {z : ℂ} (hz : z ∈ B) : κ (g z) Vᶜ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    simpa only [mem_compl_iff,not_not] using hConditional (g z) hz
  have hL := lintegral_restrict_eigenpairMeasure_of_kernel hg h hU hG
  have hE (p : EigenpairMark W L) : G p.2 =
      (Prod.snd ⁻¹' Vᶜ).indicator (1 : EigenpairMark W L → ℝ≥0∞) p := by
    unfold G
    by_cases hp : p.2 ∈ Vᶜ
    · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ Prod.snd ⁻¹' Vᶜ from hp)]
      rfl
    · rw [indicator_of_notMem hp,indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Vᶜ from hp)]
  simp_rw [hE] at hL
  rw [lintegral_indicator_one (measurable_snd hV.compl)] at hL
  have hR : (∫⁻ z in B, D z * ∫⁻ P, G P ∂κ (g z)) = 0 := by
    trans ∫⁻ _z in B, (0:ℝ≥0∞)
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hg hU)] with z hz
      rw [show (∫⁻ P, G P ∂κ (g z)) = κ (g z) Vᶜ from lintegral_indicator_one hV.compl,hZero hz,mul_zero]
    · exact lintegral_zero
  apply ae_iff.mpr
  change (μ.restrict A) (Prod.snd ⁻¹' Vᶜ) = 0
  exact hL.trans hR

set_option maxHeartbeats 7300000 in
theorem integral_and_abs_sub_mass_mul_le_of_kernel_integral
    {μ : Measure (EigenpairMark W L)} [IsFiniteMeasure μ]
    {κ : Kernel ℂ (BandMatrix W L)} [IsMarkovKernel κ]
    {g : ℂ → ℂ} {D : ℂ → ℝ≥0∞} (hg : Measurable g) (hD : Measurable D)
    (h : ∀ {F : EigenpairMark W L → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F p ∂μ) = ∫⁻ z, D z * ∫⁻ P, F (g z,P) ∂κ (g z))
    {U : Set ℂ} (hU : MeasurableSet U) {G : BandMatrix W L → ℝ} (hG : Measurable G)
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hConditional : ∀ z ∈ U, (0 ≤ᵐ[κ z] G) ∧ Integrable G (κ z) ∧ |(∫ P, G P ∂κ z)-a| ≤ ε) :
    let A := U ×ˢ (univ : Set (BandMatrix W L))
    IntegrableOn (G ∘ Prod.snd) A μ ∧
      |(∫ p in A, G p.2 ∂μ)-a*μ.real A| ≤ ε*μ.real A := by
  intro A
  let B := g ⁻¹' U
  let F (x : BandMatrix W L) := ENNReal.ofReal (G x)
  let I := ∫⁻ p in A, F p.2 ∂μ
  have hF : Measurable F := hG.ennreal_ofReal
  have hB : MeasurableSet B := hg hU
  have hBase : μ A = ∫⁻ z in B, D z := by
    have h' := lintegral_restrict_eigenpairMeasure_of_kernel hg h hU
      (G := fun _ ↦ (1:ℝ≥0∞)) measurable_const
    simpa only [lintegral_const,one_mul,Measure.restrict_apply_univ,measure_univ,mul_one] using h'
  have hLin : I = ∫⁻ z in B, D z * ∫⁻ P, F P ∂κ (g z) :=
    lintegral_restrict_eigenpairMeasure_of_kernel hg h hU hF
  have hBounds {z : ℂ} (hz : z ∈ B) :
      ENNReal.ofReal (a-ε) ≤ (∫⁻ P, F P ∂κ (g z)) ∧
        (∫⁻ P, F P ∂κ (g z)) ≤ ENNReal.ofReal (a+ε) := by
    obtain ⟨h₀,hI,hE⟩ := hConditional (g z) hz
    change ENNReal.ofReal (a-ε) ≤ (∫⁻ P, ENNReal.ofReal (G P) ∂κ (g z)) ∧
      (∫⁻ P, ENNReal.ofReal (G P) ∂κ (g z)) ≤ ENNReal.ofReal (a+ε)
    rw [← ofReal_integral_eq_lintegral_ofReal hI h₀]
    obtain ⟨hLo,hUp⟩ := abs_le.mp hE
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith only [hLo]),
      ENNReal.ofReal_le_ofReal (by linarith only [hUp])⟩
  have hUp : I ≤ ENNReal.ofReal (a+ε)*μ A := by
    rw [hLin,hBase,mul_comm (ENNReal.ofReal (a+ε)),← lintegral_mul_const _ hD]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB] with z hz
    have hb := (hBounds hz).2
    gcongr
  have hLow : ENNReal.ofReal (a-ε)*μ A ≤ I := by
    rw [hLin,hBase,mul_comm (ENNReal.ofReal (a-ε)),← lintegral_mul_const _ hD]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB] with z hz
    have hb := (hBounds hz).1
    gcongr
  have hN : ENNReal.ofReal (a+ε)*μ A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hIN : I ≠ ∞ := ne_top_of_le_ne_top hN hUp
  have hNN : 0 ≤ᵐ[μ.restrict A] G ∘ Prod.snd :=
    ae_snd_restrict_eigenpairMeasure_of_kernel hg h hU (measurableSet_le measurable_const hG)
      (fun z hz ↦ (hConditional z hz).1)
  have hI : IntegrableOn (G ∘ Prod.snd) A μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hG.comp measurable_snd).aestronglyMeasurable hNN).mp hIN
  have hV : I.toReal = ∫ x in A, G x.2 ∂μ := by
    change (∫⁻ x in A, ENNReal.ofReal ((G ∘ Prod.snd) x) ∂μ).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal hI hNN]
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hNN)]
    rfl
  refine ⟨hI,?_⟩
  have hUpper : (∫ x in A, G x.2 ∂μ) ≤ (a+ε)*μ.real A := by
    simpa only [hV,ENNReal.toReal_mul,ENNReal.toReal_ofReal (add_nonneg ha hε),measureReal_def]
      using ENNReal.toReal_mono hN hUp
  have hLower : (a-ε)*μ.real A ≤ ∫ x in A, G x.2 ∂μ := by
    by_cases hC : 0 ≤ a-ε
    · simpa only [hV,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,measureReal_def]
        using ENNReal.toReal_mono hIN hLow
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) measureReal_nonneg).trans
        (integral_nonneg_of_ae hNN)
  rw [add_mul] at hUpper
  rw [sub_mul] at hLower
  rw [abs_le]
  exact ⟨by linarith only [hLower],by linarith only [hUpper]⟩

end NHBandPoisson
