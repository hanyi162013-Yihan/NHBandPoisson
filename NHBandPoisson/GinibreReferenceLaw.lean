module

public import NHBandPoisson.FiniteGinibreWindowMoments
public import NHBandPoisson.GinibreProcessConvergence
public import NHBandPoisson.GinibreProcessWindowLimit
public import NHBandPoisson.GinibreWindowLawUniqueness
public import NHBandPoisson.SetwiseMomentConvergence
public import NHBandPoisson.WindowConfigurationInvariant
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Existence of the infinite Ginibre reference law from the finite determinant laws. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

private theorem measurable_map_configuration_range_eq_one
    (P : Measure WindowConfigurationState) [IsProbabilityMeasure P] :
    P.map FinitePlanarPoisson.configuration (range FinitePlanarPoisson.configuration) = 1 := by
  rw [Measure.map_apply FinitePlanarPoisson.continuous_configuration.measurable
    measurableSet_range_windowConfiguration]
  rw [show FinitePlanarPoisson.configuration ⁻¹' range FinitePlanarPoisson.configuration = univ
    from eq_univ_of_forall fun p ↦ ⟨p,rfl⟩]
  exact measure_univ

set_option maxHeartbeats 2000000 in
theorem hasGinibreWindowLaws_of_tendsto_finiteGinibreProcessLaw
    {G : ProbabilityMeasure PlanarVagueMeasure} {u : ℕ → ℕ} (hu : StrictMono u)
    (hG : Tendsto (finiteGinibreProcessLaw ∘ u) atTop (𝓝 G)) : HasGinibreWindowLaws G := by
  intro B hB hBound
  obtain ⟨R,hR⟩ := hBound.subset_closedBall (0:ℂ)
  have hBfinite : (volume : Measure ℂ) B ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono hR)
  let σ := (volume : Measure ℂ).restrict B
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hBfinite
  let T := fun p : PlanarVagueMeasure ↦ p.restrict B
  have hT : Measurable T := PlanarVagueMeasure.measurable_restrict hB
  let P (n : ℕ) := finiteGinibreWindowStateLaw (u n) B
  let _ (n : ℕ) : IsProbabilityMeasure (P n) := isProbabilityMeasure_finiteGinibreWindowStateLaw _ hB
  let F := FinitePlanarPoisson.configuration
  have hF : Measurable F := FinitePlanarPoisson.continuous_configuration.measurable
  let ν := (G : Measure PlanarVagueMeasure).map T
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  let H := enumerateWindowConfiguration
  have hH : Measurable H := measurable_enumerateWindowConfiguration
  let μ := ν.map H
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance
  let μs (n : ℕ) := ((P n).map F).map H
  let _ (n : ℕ) : IsProbabilityMeasure (μs n) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance)
  have hSetwise (E : Set PlanarVagueMeasure) (hE : MeasurableSet E) :
      Tendsto (fun n ↦ ((P n).map F) E) atTop (𝓝 (ν E)) := by
    have hReal : Tendsto (fun n ↦ ((P n).map F).real E) atTop (𝓝 (ν.real E)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [eventually_finiteGinibreRestriction_variation_of_tendsto hu hG hB hBound hε]
        with n hn
      rw [Real.dist_eq,← map_finiteGinibreProcessLaw_restrict (u n) hB]
      exact hn E hE
    have h := ENNReal.tendsto_ofReal hReal
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  have hSupport : ∀ᵐ p ∂ν, p ∈ range F := by
    apply (mem_ae_iff_prob_eq_one measurableSet_range_windowConfiguration).mpr
    have h := hSetwise (range F) measurableSet_range_windowConfiguration
    have hConst (n : ℕ) : ((P n).map F) (range F) = 1 :=
      measurable_map_configuration_range_eq_one (P n)
    simp_rw [hConst] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hMap : μ.map F = ν := by
    rw [Measure.map_map hF hH]
    have hm : F ∘ H =ᵐ[ν] id := hSupport.mono fun _ hp ↦ configuration_enumerateWindowConfiguration hp
    rw [Measure.map_congr hm,Measure.map_id]
  refine ⟨⟨μ,inferInstance⟩,hMap,?_⟩
  have hμs (S : Set WindowConfigurationState) (hS : MeasurableSet S) :
      Tendsto (fun n ↦ μs n S) atTop (𝓝 (μ S)) := by
    simp only [μs,μ,Measure.map_apply hH hS]
    exact hSetwise (H ⁻¹' S) (hH hS)
  intro k _hk
  let ψ := windowTupleMeasure σ k
  let _ : IsFiniteMeasure ψ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin k ↦ σ)))
  have hDenInt : Integrable (ginibreFactorialDensity (k := k)) ψ := by
    apply Integrable.of_bound (continuous_ginibreFactorialDensity k).measurable.aestronglyMeasurable
      ((Real.pi⁻¹)^k)
    exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (ginibreFactorialDensity_nonneg x)]
      exact ginibreFactorialDensity_le x
  refine ⟨hDenInt,?_⟩
  intro a ha haM hA
  let A (p : WindowConfigurationState) := windowSubconfigurationSum a k p
  have hAM : Measurable A := measurable_windowSubconfigurationSum k a ha haM
  obtain ⟨C,hC⟩ := hA
  let c := max C 0
  have hc : 0 ≤ c := le_max_right _ _
  have hAbs (p : WindowConfigurationState) : |A p| ≤ c*(2:ℝ)^p.1 :=
    abs_windowSubconfigurationSum_le_two_pow a k hc (fun l hl ↦ (hC l hl).trans (le_max_left _ _)) p
  have hEqual (p : WindowConfigurationState) : F (H (F p)) = F p :=
    configuration_enumerateWindowConfiguration ⟨p,rfl⟩
  have hSame (p : WindowConfigurationState) : A (H (F p)) = A p :=
    windowSubconfigurationSum_eq_of_configuration_eq (hEqual p) a ha k
  let M := c^2 * Real.exp (3*((volume : Measure ℂ).real B / Real.pi))
  have hSq (n : ℕ) : (∫⁻ p, ENNReal.ofReal (A p ^ 2) ∂μs n) ≤ ENNReal.ofReal M := by
    have hf : Measurable (fun p ↦ ENNReal.ofReal (A p ^ 2)) :=
      (hAM.pow_const 2).ennreal_ofReal
    change (∫⁻ p, ENNReal.ofReal (A p ^ 2) ∂((P n).map F).map H) ≤ _
    rw [Measure.map_map hH hF,lintegral_map hf (hH.comp hF)]
    simp_rw [Function.comp_def,hSame]
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal (c^2) * (4 : ℝ≥0∞)^p.1 ∂P n := by
        apply lintegral_mono
        intro p
        have he : (c * (2:ℝ)^p.1)^2 = c^2 * (4:ℝ)^p.1 := by
          rw [mul_pow,pow_right_comm (2:ℝ)]
          norm_num
        have h := pow_le_pow_left₀ (abs_nonneg _) (hAbs p) 2
        rw [sq_abs,he] at h
        have h' := ENNReal.ofReal_le_ofReal h
        rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by norm_num : 0 ≤ (4:ℝ))] at h'
        simpa only [ENNReal.ofReal_ofNat] using h'
      _ ≤ _ := by
        have hb : Measurable (fun p : WindowConfigurationState ↦ (4 : ℝ≥0∞)^p.1) :=
          (measurable_of_countable (fun j : ℕ ↦ (4 : ℝ≥0∞)^j)).comp measurable_fst
        change _ ≤ ENNReal.ofReal (c^2 * Real.exp (3*((volume : Measure ℂ).real B / Real.pi)))
        rw [lintegral_const_mul _ hb,ENNReal.ofReal_mul (sq_nonneg _)]
        gcongr
        exact lintegral_four_pow_finiteGinibreWindowStateLaw_le _ hB hBfinite
  obtain ⟨hAI,hAL⟩ := integrable_and_tendsto_integral_of_setwise_of_sq μs μ hμs hAM
    (by dsimp [M]; positivity) hSq
  refine ⟨hAI,?_⟩
  let g (x : Fin k → ℂ) := a (List.ofFn x)
  have hD (n : ℕ) :
      (∫ p, A p ∂μs n) = (∫ x, g x * finiteGinibreDensity (u n) x ∂ψ) / k.factorial := by
    change (∫ p, A p ∂((P n).map F).map H) = _
    rw [Measure.map_map hH hF,integral_map (hH.comp hF).aemeasurable hAM.aestronglyMeasurable]
    simp_rw [Function.comp_def,hSame]
    exact ((finiteGinibreWindowStateLaw_hasWindowFactorialDensityAt (u n) k hB).test a ha haM
      ⟨C,hC⟩).2
  have hR : Tendsto (fun n ↦ ∫ x, g x * finiteGinibreDensity (u n) x ∂ψ) atTop
      (𝓝 (∫ x, g x * ginibreFactorialDensity x ∂ψ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ c * (Real.pi⁻¹)^k)
    · exact fun n ↦ (haM.mul (continuous_finiteGinibreDensity (u n) k).measurable).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (finiteGinibreDensity_nonneg (u n) x)]
      exact mul_le_mul ((hC _ List.length_ofFn).trans (le_max_left _ _)) (finiteGinibreDensity_le _ _)
        (finiteGinibreDensity_nonneg _ _) hc
    · exact Eventually.of_forall fun x ↦ ((tendsto_finiteGinibreDensity x).comp hu.tendsto_atTop).const_mul _
  have hRL := hR.div_const (k.factorial : ℝ)
  simp_rw [hD] at hAL
  exact tendsto_nhds_unique hAL hRL

theorem existsUnique_hasGinibreWindowLaws : ∃! G : ProbabilityMeasure PlanarVagueMeasure,
    HasGinibreWindowLaws G := by
  obtain ⟨G,u,hu,hG⟩ := exists_tendsto_subseq_finiteGinibreProcessLaw
  have h := hasGinibreWindowLaws_of_tendsto_finiteGinibreProcessLaw hu hG
  exact ⟨G,h,fun J h' ↦ h'.unique h
    (innerRegularWRT_isCompact_isOpen (J : Measure PlanarVagueMeasure))
    (innerRegularWRT_isCompact_isOpen (G : Measure PlanarVagueMeasure))⟩

/-- The infinite Ginibre process defined by its window factorial densities. -/
def ginibreReferenceLaw : ProbabilityMeasure PlanarVagueMeasure :=
  Classical.choose (ExistsUnique.exists existsUnique_hasGinibreWindowLaws)

theorem hasGinibreWindowLaws_ginibreReferenceLaw : HasGinibreWindowLaws ginibreReferenceLaw :=
  Classical.choose_spec (ExistsUnique.exists existsUnique_hasGinibreWindowLaws)

theorem eventually_uniform_ringGinibreReferenceVariation_of_correlationData
    {W L : ℕ → ℕ} {δ : ℝ} (h : RingGinibreCorrelationData W L δ)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ bulk δ, ∀ E : Set PlanarVagueMeasure, MeasurableSet E →
      |((scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
        (ginibreUnfoldingScale (W n) (L n)) a : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)).real E -
        ((ginibreReferenceLaw : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)).real E| < ε :=
  eventually_uniform_ringGinibreWindowVariation_of_correlationData h hWide
    hasGinibreWindowLaws_ginibreReferenceLaw hB hBound hε

theorem tendsto_ringGinibreReferenceLaw_of_correlationData
    {W L : ℕ → ℕ} {δ : ℝ} (h : RingGinibreCorrelationData W L δ)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (a : ℕ → ℂ) (ha : ∀ n, a n ∈ bulk δ) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (ginibreUnfoldingScale (W n) (L n)) (a n)) atTop (𝓝 ginibreReferenceLaw) :=
  tendsto_ringGinibrePointProcess_of_correlationData h hWide hasGinibreWindowLaws_ginibreReferenceLaw
    (innerRegularWRT_isCompact_isOpen (ginibreReferenceLaw : Measure PlanarVagueMeasure)) a ha

end NHBandPoisson
