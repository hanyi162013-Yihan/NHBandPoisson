module

public import NHBandPoisson.PoissonGaussianTranslationCancellation
public import NHBandPoisson.CircularGaussianProductAtomless
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! A family of independent circular Gaussian translations with bounded
variances can be removed from a weak Poisson limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace NHBandPoisson

theorem circularGaussian_scaled_real_map (σ : ℝ≥0) (s : ℝ) :
    (circularGaussian σ).map (fun z ↦ z*(s:ℂ)) = circularGaussian (σ*(s^2).toNNReal) := by
  rw [circularGaussian_map_mul_const]
  have h : ‖(s:ℂ)‖₊^2 = (s^2).toNNReal := by
    apply NNReal.coe_injective
    change ‖(s:ℂ)‖^2 = ((s^2).toNNReal:ℝ)
    rw [Real.coe_toNNReal _ (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h]

theorem continuous_circularGaussianProbability : Continuous circularGaussianProbability := by
  apply continuous_iff_seqContinuous.mpr
  intro σ v hv
  let D (s : ℝ≥0) (z : ℂ) := z*(Real.sqrt (s:ℝ):ℂ)
  have hD (s : ℝ≥0) : Measurable (D s) := measurable_id.mul measurable_const
  have hLaw (s : ℝ≥0) : observationLaw (circularGaussian 1) (hD s) = circularGaussianProbability s := by
    apply ProbabilityMeasure.toMeasure_injective
    change (circularGaussian 1).map (D s) = _
    rw [show D s = (fun z : ℂ ↦ z*(Real.sqrt (s:ℝ):ℂ)) from rfl,
      circularGaussian_scaled_real_map, Real.sq_sqrt s.coe_nonneg, one_mul]
    exact congrArg circularGaussian (NNReal.coe_injective (Real.coe_toNNReal _ s.coe_nonneg))
  have hPath (z : ℂ) : Continuous (fun s : ℝ≥0 ↦ D s z) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val))
  have h := tendsto_observationLaw_of_ae_tendsto (circularGaussian 1) (fun n ↦ hD (σ n)) (hD v)
    (Eventually.of_forall fun z ↦ ((hPath z).tendsto v).comp hv)
  rw [← hLaw v]
  exact h.congr fun n ↦ hLaw (σ n)

private theorem probabilityMeasure_toMeasure_range {X : Type*} [MeasurableSpace X]
    (P : ℕ → ProbabilityMeasure X) :
    {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ range P} =
      range (fun n ↦ (P n : Measure X)) := by
  ext U
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self n
  · rintro ⟨n, rfl⟩
    exact ⟨P n,mem_range_self n,rfl⟩

set_option maxHeartbeats 5100000 in
theorem isCompact_closure_range_of_randomlyTranslatedPlanarLaw
    (D : ℕ → ProbabilityMeasure ℂ) (P : ℕ → ProbabilityMeasure PlanarVagueMeasure)
    (hD : IsCompact (closure (range D)))
    (hQ : IsCompact (closure (range (fun n ↦ randomlyTranslatedPlanarLaw (D n) (P n))))) :
    IsCompact (closure (range P)) := by
  let := upgradeIsCompletelyMetrizable PlanarVagueMeasure
  let Y := PlanarVagueMeasure
  let Q (n : ℕ) := randomlyTranslatedPlanarLaw (D n) (P n)
  let T (p : ℂ × Y) := PlanarVagueMeasure.translate p.1 p.2
  let F (p : ℂ × Y) := (p.1,T p)
  let G (p : ℂ × Y) := PlanarVagueMeasure.translate (-p.1) p.2
  have hT : Continuous T := PlanarVagueMeasure.continuous_translate_joint.comp continuous_swap
  have hF : Continuous F := continuous_fst.prodMk hT
  have hG : Continuous G := PlanarVagueMeasure.continuous_translate_joint.comp
    (continuous_snd.prodMk continuous_fst.neg)
  let R (n : ℕ) := ((D n).prod (P n)).map F
  have hRF (n : ℕ) : ((R n : ProbabilityMeasure (ℂ × Y)) : Measure (ℂ × Y)).fst = (D n : Measure ℂ) := by
    change (((D n : Measure ℂ).prod (P n : Measure Y)).map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst hF.measurable, show Prod.fst ∘ F = Prod.fst from rfl,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hRS (n : ℕ) : ((R n : ProbabilityMeasure (ℂ × Y)) : Measure (ℂ × Y)).snd = (Q n : Measure Y) := by
    change (((D n : Measure ℂ).prod (P n : Measure Y)).map F).map Prod.snd =
      ((D n : Measure ℂ).prod (P n : Measure Y)).map T
    rw [Measure.map_map measurable_snd hF.measurable]
    rfl
  have hInv : G ∘ F = Prod.snd := by
    funext p
    change PlanarVagueMeasure.translate (-p.1) (PlanarVagueMeasure.translate p.1 p.2) = p.2
    rw [PlanarVagueMeasure.translate_translate, neg_add_cancel, PlanarVagueMeasure.translate_zero]
  have hP (n : ℕ) : (R n : Measure (ℂ × Y)).map G = (P n : Measure Y) := by
    change (((D n : Measure ℂ).prod (P n : Measure Y)).map F).map G = _
    rw [Measure.map_map hG.measurable hF.measurable,hInv,Measure.map_snd_prod,measure_univ,one_smul]
  have hDT := isTightMeasureSet_of_isCompact_closure hD
  have hQT := isTightMeasureSet_of_isCompact_closure hQ
  rw [probabilityMeasure_toMeasure_range D] at hDT
  change IsTightMeasureSet {((μ : ProbabilityMeasure Y) : Measure Y) | μ ∈ range Q} at hQT
  rw [probabilityMeasure_toMeasure_range Q] at hQT
  have hRT : IsTightMeasureSet (range fun n ↦ (R n : Measure (ℂ × Y))) := by
    apply IsTightMeasureSet.prodMk
    · rw [← range_comp']
      simpa only [hRF] using hDT
    · rw [← range_comp']
      simpa only [hRS] using hQT
  apply isCompact_closure_of_isTightMeasureSet
  rw [probabilityMeasure_toMeasure_range P, ← show range (fun n ↦ (R n : Measure (ℂ × Y)).map G) =
      range (fun n ↦ (P n : Measure Y)) by simp only [hP], range_comp']
  exact hRT.map hG

set_option maxHeartbeats 4500000 in
theorem tendsto_planarLaw_of_bounded_gaussianTranslations
    (P : ℕ → ProbabilityMeasure PlanarVagueMeasure) (v : ℕ → ℝ≥0)
    {C : ℝ≥0} (hBound : ∀ n, v n ≤ C)
    (hWeak : Tendsto (fun n ↦ randomlyTranslatedPlanarLaw (circularGaussianProbability (v n)) (P n))
      atTop (𝓝 unitPlanarPoissonLaw)) :
    Tendsto P atTop (𝓝 unitPlanarPoissonLaw) := by
  let D (n : ℕ) := circularGaussianProbability (v n)
  let Q (n : ℕ) := randomlyTranslatedPlanarLaw (D n) (P n)
  have hK : IsCompact (Icc 0 C) := isCompact_Icc
  have hDC : IsCompact (closure (range D)) := by
    have hImg := hK.image continuous_circularGaussianProbability
    apply hImg.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hImg.isClosed
    rintro _ ⟨n,rfl⟩
    exact ⟨v n,⟨by positivity, hBound n⟩,rfl⟩
  have hQC : IsCompact (closure (range Q)) := by
    have h := hWeak.isCompact_insert_range
    exact h.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) h.isClosed)
  have hPC := isCompact_closure_range_of_randomlyTranslatedPlanarLaw D P hDC hQC
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨P₀, _, s, hs, hP₀⟩ :=
    hPC.isSeqCompact (x := P ∘ r) (fun n ↦ subset_closure (mem_range_self (r n)))
  obtain ⟨v₀, _, t, ht, hv₀⟩ := hK.isSeqCompact (x := v ∘ r ∘ s)
    (fun n ↦ ⟨by positivity,hBound (r (s n))⟩)
  have hPL : Tendsto (P ∘ r ∘ s ∘ t) atTop (𝓝 P₀) :=
    hP₀.comp ht.tendsto_atTop
  have hDL : Tendsto (D ∘ r ∘ s ∘ t) atTop (𝓝 (circularGaussianProbability v₀)) :=
    (continuous_circularGaussianProbability.tendsto v₀).comp hv₀
  have hQL : Tendsto (Q ∘ r ∘ s ∘ t) atTop (𝓝 unitPlanarPoissonLaw) :=
    hWeak.comp (hr.comp (hs.comp ht).tendsto_atTop)
  have hQ₀ : Tendsto (Q ∘ r ∘ s ∘ t) atTop
      (𝓝 (randomlyTranslatedPlanarLaw (circularGaussianProbability v₀) P₀)) :=
    continuous_randomlyTranslatedPlanarLaw.continuousAt.tendsto.comp (hDL.prodMk_nhds hPL)
  have hEq := eq_unitPlanarPoissonLaw_of_gaussian_translation v₀ P₀ (tendsto_nhds_unique hQ₀ hQL)
  exact ⟨s ∘ t, hEq ▸ hPL⟩

end NHBandPoisson

