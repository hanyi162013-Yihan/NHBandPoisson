module

public import NHBandPoisson.RingWindowMarkedIntegrability
public import NHBandPoisson.CriticalRingWindowJointMomentBounds
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficitKolmogorov

/-! A uniform total variation bound for the conditional eigenline
marks also bounds their expected spectral-window sampling law. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

theorem tvDist_le_two_mul_of_forall_probReal_sub_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
    (h : ∀ S : Set Y, MeasurableSet S → |P.real S-Q.real S| ≤ ε) : tvDist P Q ≤ 2*ε := by
  obtain ⟨S,hS⟩ := exists_isHahnDecomposition P Q
  rw [hS.tvDist_eq]
  have h₁ := (abs_le.mp (h S hS.measurableSet)).1
  have h₂ := (abs_le.mp (h Sᶜ hS.measurableSet.compl)).2
  linarith only [h₁,h₂]

theorem abs_integral_ringWindowMarkProbability_sub_le_of_uniform_rightKernel
    {Y : Type*} [MeasurableSpace Y] {m k : ℕ} (hk : 4 ≤ k+1)
    (y₀ : Y) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hPos : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    {r : ℝ} (hSub : ∀ z ∈ U, ‖z‖ ≤ r)
    {F : BandMatrix (m+2) (k+1) → Y} (hF : Measurable F)
    {G : Y → ℝ} (hG : Measurable G) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hCond : ∀ z : ℂ, ‖z‖ ≤ r →
      let κ := rightPointwiseEigenlineKernel (m+1) k z
      (0 ≤ᵐ[κ] G ∘ F) ∧ Integrable (G ∘ F) κ ∧ |(∫ P, G (F P) ∂κ)-a| ≤ ε) :
    |(∫ y, G y ∂(ringWindowMarkProbability y₀ left U F : Measure Y))-a| ≤ ε := by
  let W := m+2
  let L := k+1
  let μ := rightEigenpairCountingMeasure W L
  let ν := leftEigenpairCountingMeasure W L
  let Λ := orientedRingEigenpairCountingMeasure W L left
  let D := U ×ˢ (univ : Set (BandMatrix W L))
  let c := (expectedSpectrum (matrixLaw W L)).real U
  let _ : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _⟩
  let _ : IsFiniteMeasure ν := by
    unfold ν
    rw [leftEigenpairCountingMeasure_eq_map]
    change IsFiniteMeasure (μ.map conjugateSpectralMark)
    infer_instance
  let _ : IsMarkovKernel (rightPointwiseEigenlineKernel (m+1) k) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ hk
  let _ : IsMarkovKernel (leftPointwiseEigenlineKernel (m+1) k) :=
    isMarkovKernel_leftPointwiseEigenlineKernel _ _ hk
  have hMass : Λ.real D = c := by
    unfold c
    rw [measureReal_def,measureReal_def]
    have hEq : Λ D = expectedSpectrum (matrixLaw W L) U := by
      cases left
      · exact rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum hU
      · exact leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum hU
    rw [hEq]
  have hW := (measurable_const (a := pinnedChartMassConstantWidth (m+1) k)).mul
    (measurable_pinnedProfilePartition (m+1) k)
  have hR := integral_and_abs_sub_mass_mul_le_of_kernel_integral (g := id) measurable_id hW
    (lintegral_countingMeasure_rightPointwiseEigenlineKernel _ _ hk) hU (hG.comp hF) (a := a) (ε := ε)
    ha hε (fun z hz ↦ hCond z (hSub z hz))
  have hL := integral_and_abs_sub_mass_mul_le_of_kernel_integral (g := Complex.conjCLE)
    Complex.conjCLE.continuous.measurable hW
    (lintegral_countingMeasure_leftPointwiseEigenlineKernel _ _ hk) hU (hG.comp hF) (a := a) (ε := ε)
    ha hε (fun z hz ↦ by
      rw [leftPointwiseEigenlineKernel,Kernel.comap_apply]
      exact hCond (Complex.conjCLE z) (by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hSub z hz))
  have hB : |(∫ p in D, G (F p.2) ∂Λ)-a*Λ.real D| ≤ ε*Λ.real D := by
    cases left
    · exact hR.2
    · exact hL.2
  have hN := integral_ringWindowMark_eq_mass_mul y₀ left hU hF hG
  change (∫ p in D, G (F p.2) ∂Λ) = c*∫ y, G y ∂(ringWindowMarkProbability y₀ left U F : Measure Y) at hN
  rw [hN,hMass,mul_comm a c,← mul_sub,abs_mul,abs_of_pos hPos,mul_comm ε] at hB
  exact le_of_mul_le_mul_left hB hPos

theorem tvDist_ringWindowMarkProbability_le_of_uniform_rightKernel
    {Y : Type*} [MeasurableSpace Y] {m k : ℕ} (hk : 4 ≤ k+1)
    (y₀ : Y) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hPos : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    {r : ℝ} (hSub : ∀ z ∈ U, ‖z‖ ≤ r)
    {F : BandMatrix (m+2) (k+1) → Y} (hF : Measurable F)
    (Q : ProbabilityMeasure Y) {ε : ℝ} (hε : 0 ≤ ε)
    (hUniform : ∀ z : ℂ, ‖z‖ ≤ r →
      tvDist ((rightPointwiseEigenlineKernel (m+1) k z).map F) (Q : Measure Y) ≤ ε) :
    tvDist (ringWindowMarkProbability y₀ left U F : Measure Y) (Q : Measure Y) ≤ ε := by
  let P := (ringWindowMarkProbability y₀ left U F : Measure Y)
  let Q₀ := (Q : Measure Y)
  let _ : IsMarkovKernel (rightPointwiseEigenlineKernel (m+1) k) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ hk
  refine (tvDist_le_two_mul_of_forall_probReal_sub_le P Q₀ (ε := ε/2) ?_).trans_eq (by ring)
  intro S hS
  let J := S.indicator (1 : Y → ℝ)
  let G := J ∘ F
  let a := Q₀.real S
  have hJ : Measurable J := measurable_const.indicator hS
  have hG : Measurable G := hJ.comp hF
  have hValue (μ : Measure Y) : (∫ x, J x ∂μ) = μ.real S := by
    unfold J
    rw [integral_indicator hS]
    exact setIntegral_one_eq_measureReal
  have hCond (z : ℂ) (hz : ‖z‖ ≤ r) :
      let κ := rightPointwiseEigenlineKernel (m+1) k z
      (0 ≤ᵐ[κ] G) ∧ Integrable G κ ∧ |(∫ P, G P ∂κ)-a| ≤ ε/2 := by
    intro κ
    have hF₀ (P : BandMatrix (m+2) (k+1)) : 0 ≤ G P := by
      change 0 ≤ S.indicator (1 : Y → ℝ) (F P)
      by_cases hp : F P ∈ S
      · rw [indicator_of_mem hp]; norm_num
      · rw [indicator_of_notMem hp]
    have hInt : Integrable G κ := by
      apply integrable_of_measurable_abs_le (M := 1) hG
      intro P
      rw [abs_of_nonneg (hF₀ P)]
      change S.indicator (1 : Y → ℝ) (F P) ≤ 1
      by_cases hp : F P ∈ S
      · rw [indicator_of_mem hp]; norm_num
      · rw [indicator_of_notMem hp]; norm_num
    have hProb : IsProbabilityMeasure (κ.map F) :=
      (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
    refine ⟨ae_of_all _ hF₀,hInt,?_⟩
    have he : (∫ P, G P ∂κ) = (κ.map F).real S := by
      rw [← hValue (κ.map F),integral_map hF.aemeasurable hJ.aestronglyMeasurable]
      rfl
    rw [he]
    exact (abs_probReal_sub_le_half_tvDist (κ.map F) Q₀ hS).trans
      (div_le_div_of_nonneg_right (hUniform z hz) (by norm_num))
  rw [← hValue P]
  exact abs_integral_ringWindowMarkProbability_sub_le_of_uniform_rightKernel hk
    y₀ left hU hPos hSub hF hJ (show 0 ≤ a from measureReal_nonneg) (div_nonneg hε (by norm_num)) hCond

end NHBandPoisson
