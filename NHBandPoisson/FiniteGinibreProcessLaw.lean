module

public import NHBandPoisson.FiniteGinibreWindowConvergence
public import NHBandPoisson.PlanarVagueMeasureEmbedding
public import NHBandPoisson.PlanarVaguePolish
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Tightness of finite Ginibre configuration laws in the planar vague topology. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped Topology BigOperators ENNReal CompactlySupported

namespace NHBandPoisson

def finiteGinibreProcessLaw (N : ℕ) : ProbabilityMeasure PlanarVagueMeasure :=
  ⟨(finiteGinibreTupleLaw N).map PlanarVagueMeasure.ofFinite,
    (Measure.isProbabilityMeasure_map_iff
      PlanarVagueMeasure.continuous_ofFinite.measurable.aemeasurable).mpr inferInstance⟩

theorem map_finiteGinibreProcessLaw_restrict (N : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    (finiteGinibreProcessLaw N : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B) =
      (finiteGinibreWindowStateLaw N B).map FinitePlanarPoisson.configuration := by
  change ((finiteGinibreTupleLaw N).map PlanarVagueMeasure.ofFinite).map _ = _
  rw [Measure.map_map (PlanarVagueMeasure.measurable_restrict hB)
    PlanarVagueMeasure.continuous_ofFinite.measurable,finiteGinibreWindowStateLaw,
    Measure.map_map FinitePlanarPoisson.continuous_configuration.measurable
      (FinitePlanarPoisson.measurable_windowState hB)]
  congr 1
  funext x
  apply PlanarVagueMeasure.measurableEmbedding_measure.injective
  exact (FinitePlanarPoisson.measure_configuration_windowState_eq_restrict B hB x).symm

private def oneLabelEmbedding (N : ℕ) : (Fin 1 ↪ Fin N) ≃ Fin N where
  toFun e := e 0
  invFun j := ⟨fun _ ↦ j,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  left_inv e := Function.Embedding.ext_iff.mpr fun i ↦ congrArg e (Subsingleton.elim 0 i)
  right_inv _ := rfl

theorem lintegral_finiteGinibreTupleLaw_sum (N : ℕ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : Fin N → ℂ, ∑ i, g (x i) ∂finiteGinibreTupleLaw N) =
      ∫⁻ z, ENNReal.ofReal (finiteGinibreDensity N (fun _ : Fin 1 ↦ z)) * g z := by
  let f (x : Fin 1 → ℂ) := g (x 0)
  have hf : Measurable f := hg.comp (measurable_pi_apply 0)
  calc
    _ = ∑ i : Fin N, ∫⁻ x : Fin N → ℂ, g (x i) ∂finiteGinibreTupleLaw N :=
      lintegral_finsetSum _ (fun i _ ↦ hg.comp (measurable_pi_apply i))
    _ = ∑ e : Fin 1 ↪ Fin N, ∫⁻ x : Fin N → ℂ, g (x (e 0)) ∂finiteGinibreTupleLaw N :=
      (Equiv.sum_comp (oneLabelEmbedding N) _).symm
    _ = ∫⁻ x, f x ∂tupleFactorialIntensity (finiteGinibreTupleLaw N) id 1 := by
      rw [tupleFactorialIntensity,lintegral_finsetSum_measure]
      apply Finset.sum_congr rfl
      intro e _
      have he : Measurable (fun x : Fin N → ℂ ↦ id x ∘ e) :=
        Measurable.of_eval (fun j ↦ measurable_pi_apply (e j))
      exact (lintegral_map hf he).symm
    _ = ∫⁻ x : Fin 1 → ℂ, ENNReal.ofReal (finiteGinibreDensity N x) * f x := by
      rw [tupleFactorialIntensity_finiteGinibre,finiteGinibreRawMeasure,
        lintegral_withDensity_eq_lintegral_mul _ (continuous_finiteGinibreDensity N 1).measurable.ennreal_ofReal hf]
      rfl
    _ = _ := by
      let E := MeasurableEquiv.funUnique (Fin 1) ℂ
      have hE := (volume_preserving_funUnique (Fin 1) ℂ).symm E
      let H (x : Fin 1 → ℂ) := ENNReal.ofReal (finiteGinibreDensity N x) * f x
      have hH : Measurable H := (continuous_finiteGinibreDensity N 1).measurable.ennreal_ofReal.mul hf
      exact (hE.lintegral_comp hH).symm

theorem lintegral_finiteGinibreProcessLaw_norm_test_le (N : ℕ) (f : C_c(ℂ, ℝ)) :
    (∫⁻ p, ENNReal.ofReal |PlanarVagueMeasure.testIntegral f p| ∂(finiteGinibreProcessLaw N : Measure _)) ≤
      ENNReal.ofReal Real.pi⁻¹ * (∫⁻ z, ENNReal.ofReal |f z|) := by
  have hg : Measurable (fun z ↦ ENNReal.ofReal |f z|) := f.continuous.abs.measurable.ennreal_ofReal
  have hTest : Measurable (fun p ↦ ENNReal.ofReal |PlanarVagueMeasure.testIntegral f p|) :=
    (PlanarVagueMeasure.continuous_testIntegral f).abs.measurable.ennreal_ofReal
  change (∫⁻ p, ENNReal.ofReal |PlanarVagueMeasure.testIntegral f p|
    ∂(finiteGinibreTupleLaw N).map PlanarVagueMeasure.ofFinite) ≤ _
  rw [lintegral_map hTest PlanarVagueMeasure.continuous_ofFinite.measurable]
  calc
    _ ≤ ∫⁻ x : Fin N → ℂ, ∑ i, ENNReal.ofReal |f (x i)| ∂finiteGinibreTupleLaw N := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal |PlanarVagueMeasure.testIntegral f (PlanarVagueMeasure.ofFinite x)| ≤
        ∑ i, ENNReal.ofReal |f (x i)|
      rw [PlanarVagueMeasure.testIntegral_ofFinite,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      rw [lintegral_finiteGinibreTupleLaw_sum N hg,← lintegral_const_mul _ hg]
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (finiteGinibreDensity N (fun _ : Fin 1 ↦ z)) * ENNReal.ofReal |f z| ≤
        ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal |f z|
      gcongr
      simpa only [pow_one] using finiteGinibreDensity_le N (fun _ : Fin 1 ↦ z)

theorem isTightMeasureSet_finiteGinibreProcessLaw :
    IsTightMeasureSet (range fun N ↦ (finiteGinibreProcessLaw N : Measure PlanarVagueMeasure)) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  let I := PlanarVagueMeasure.VagueTestIndex
  let F (i : I) := rationalPlanarVagueTest i.1 i.2
  let w (i : I) := ENNReal.ofReal Real.pi⁻¹ * (∫⁻ z, ENNReal.ofReal |F i z|)
  have hw (i : I) : w i ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z ↦ abs_nonneg (F i z))).mp
      (F i).integrable.abs.hasFiniteIntegral).ne
  obtain ⟨a,ha,hSum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne' w hw
  let T (i : I) : ℝ≥0∞ := (a i : ℝ≥0∞)⁻¹
  have hT₀ (i : I) : T i ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top
  have hT₁ (i : I) : T i ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.coe_pos.mpr (ha i)).ne'
  let K : Set (I → ℝ) := pi univ (fun i ↦ Icc (-(T i).toReal) (T i).toReal)
  have hK : IsCompact K := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  let C := PlanarVagueMeasure.vagueCoordinates ⁻¹' K
  refine ⟨C,PlanarVagueMeasure.isClosedEmbedding_vagueCoordinates.isCompact_preimage hK,?_⟩
  rintro _ ⟨N,rfl⟩
  let μ : Measure PlanarVagueMeasure := finiteGinibreProcessLaw N
  let E (i : I) := {p : PlanarVagueMeasure | T i ≤ ENNReal.ofReal |PlanarVagueMeasure.vagueCoordinates p i|}
  have hCover : Cᶜ ⊆ ⋃ i, E i := by
    intro p hp
    by_contra h
    apply hp
    intro i _
    rw [mem_Icc,← abs_le]
    have hi : ¬ T i ≤ ENNReal.ofReal |PlanarVagueMeasure.vagueCoordinates p i| :=
      fun hi ↦ h (mem_iUnion.mpr ⟨i,hi⟩)
    have ht := ENNReal.toReal_mono (hT₁ i) (le_of_lt (lt_of_not_ge hi))
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at ht
  have hMarkov (i : I) : μ (E i) ≤ (a i : ℝ≥0∞) * w i := by
    have hM := (PlanarVagueMeasure.continuous_testIntegral (F i)).abs.measurable.ennreal_ofReal
    have h := mul_meas_ge_le_lintegral (μ := μ) hM (T i)
    change T i * μ (E i) ≤ _ at h
    have hL := lintegral_finiteGinibreProcessLaw_norm_test_le N (F i)
    change _ ≤ w i at hL
    calc
      μ (E i) ≤ (T i)⁻¹ * (T i * μ (E i)) := by
        rw [← mul_assoc,ENNReal.inv_mul_cancel (hT₀ i) (hT₁ i),one_mul]
      _ ≤ (a i : ℝ≥0∞) * w i := by
        rw [show (T i)⁻¹ = (a i : ℝ≥0∞) from inv_inv _]
        gcongr
        exact h.trans hL
  exact (((measure_mono hCover).trans (measure_iUnion_le E)).trans
    (ENNReal.tsum_le_tsum hMarkov)).trans (by simpa only [mul_comm] using hSum.le)

theorem exists_tendsto_subseq_finiteGinibreProcessLaw :
    ∃ G : ProbabilityMeasure PlanarVagueMeasure, ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (finiteGinibreProcessLaw ∘ u) atTop (𝓝 G) := by
  have hTight : IsTightMeasureSet
      { (μ : Measure PlanarVagueMeasure) | μ ∈ range finiteGinibreProcessLaw } := by
    convert isTightMeasureSet_finiteGinibreProcessLaw using 1
    ext μ
    constructor
    · rintro ⟨ν,⟨N,rfl⟩,rfl⟩
      exact ⟨N,rfl⟩
    · rintro ⟨N,rfl⟩
      exact ⟨_,⟨N,rfl⟩,rfl⟩
  obtain ⟨G,_,u,hu,hG⟩ := (isCompact_closure_of_isTightMeasureSet hTight).tendsto_subseq
    (fun N ↦ subset_closure ⟨N,rfl⟩)
  exact ⟨G,u,hu,hG⟩

end NHBandPoisson
