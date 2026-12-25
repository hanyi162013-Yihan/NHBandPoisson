module

public import NHBandPoisson.PointwiseGaussianRow
public import Mathlib.Probability.Independence.Integration

/-! Product measures of finitely many independent Gaussian row slices. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

/-- A product of coordinate densities is the density of the product of
the weighted row measures. -/
theorem pi_withDensity_coordinate_product {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, IsFiniteMeasure ((μ i).withDensity (f i))] :
    (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) =
      Measure.pi (fun i ↦ (μ i).withDensity (f i)) := by
  classical
  apply (Measure.pi_eq (μ := fun i ↦ (μ i).withDensity (f i)) ?_).symm
  intro U hU
  rw [withDensity_apply _ (.univ_pi hU), ← lintegral_indicator (.univ_pi hU)]
  let g (i : I) := (U i).indicator (f i)
  have hg (i : I) : Measurable (g i) := (hf i).indicator (hU i)
  have he : (Set.univ.pi U).indicator (fun x ↦ ∏ i, f i (x i)) =
      fun x ↦ ∏ i, g i (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi U
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      have hn : ¬∀ i, x i ∈ U i := fun h ↦ hx (fun i _ ↦ h i)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  let G (i : I) (x : ∀ i, X i) := g i (x i)
  have hInt : (∫⁻ x, ∏ i, G i x ∂Measure.pi μ) =
      ∏ i, ∫⁻ x, G i x ∂Measure.pi μ :=
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ G
      (iIndepFun_pi (fun i ↦ (hg i).aemeasurable))
      (fun i ↦ (hg i).comp (measurable_pi_apply i))
  rw [he]
  change (∫⁻ x, ∏ i, G i x ∂Measure.pi μ) = _
  rw [hInt]
  apply Finset.prod_congr rfl
  intro i _
  change (∫⁻ x, g i (x i) ∂Measure.pi μ) = _
  rw [(measurePreserving_eval (μ := μ) i).lintegral_comp (hg i)]
  exact (lintegral_indicator (hU i) (f i)).trans (withDensity_apply (f i) (hU i)).symm

/-- Scalar weights pull out of a product of finite measures. -/
theorem pi_smul_finite_measures {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (c : I → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  let (i : I) : IsFiniteMeasure (c i • μ i) := (μ i).smul_finite (hc i)
  apply Measure.pi_eq
  intro U hU
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.smul_apply, smul_eq_mul]

/-- Simultaneously solving one coefficient in each row produces a product
of regressed Gaussian rows with the product of the scalar action densities. -/
theorem pi_pinnedGaussianRowMeasure_eq {I : Type*} [Fintype I] {J : I → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {σ : ℝ≥0} (hσ : 0 < σ)
    (a : ∀ i, J i → ℂ) (p : ∀ i, J i) (ha : ∀ i, a i (p i) = 1) (u : I → ℂ) :
    Measure.pi (fun i ↦ pinnedGaussianRowMeasure σ (a i) (p i) (u i)) =
      (∏ i, circularGaussianDensity (gaussianRowActionVariance σ (a i)) (u i)) •
        (Measure.pi (fun i ↦ Measure.pi (fun _ : J i ↦ circularGaussian σ))).map
          (fun x i ↦ gaussianRowAtAction (a i) (u i) (x i)) := by
  let μ (i : I) := Measure.pi (fun _ : J i ↦ circularGaussian σ)
  let c (i : I) := circularGaussianDensity (gaussianRowActionVariance σ (a i)) (u i)
  let G (i : I) := gaussianRowAtAction (a i) (u i)
  have hG (i : I) : Measurable (G i) :=
    ((continuous_gaussianRowAtAction (a i)).comp (continuous_const.prodMk continuous_id)).measurable
  let (i : I) : IsProbabilityMeasure ((μ i).map (G i)) :=
    (Measure.isProbabilityMeasure_map_iff (hG i).aemeasurable).mpr inferInstance
  have hc (i : I) : c i ≠ ∞ := by
    dsimp only [c]
    rw [circularGaussianDensity_eq_ofReal (gaussianRowActionVariance_pos hσ ⟨p i, by simp [ha i]⟩)]
    exact ENNReal.ofReal_ne_top
  simp_rw [pinnedGaussianRowMeasure_eq hσ _ _ (ha _) _, regressedGaussianRowMeasure]
  change Measure.pi (fun i ↦ c i • (μ i).map (G i)) = _
  rw [pi_smul_finite_measures _ c hc, Measure.pi_map_pi (fun i ↦ (hG i).aemeasurable)]

set_option maxHeartbeats 650000 in
/-- The product of solved-diagonal Gaussian densities can be integrated
by sampling the independent regressed rows instead. -/
theorem lintegral_pinnedGaussianRows_eq_regression {I : Type*} [Fintype I] {J : I → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {σ : ℝ≥0} (hσ : 0 < σ)
    (a : ∀ i, J i → ℂ) (p : ∀ i, J i) (ha : ∀ i, a i (p i) = 1) (u : I → ℂ)
    {F : (∀ i, J i → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, (∏ i, circularGaussianDensity σ (u i - gaussianOffPinAction (a i) (p i) (y i))) *
        F (fun i ↦ solvedGaussianRow (a i) (p i) (u i) (y i))
      ∂Measure.pi (fun i ↦ Measure.pi (fun _ : RowOffPin (p i) ↦ circularGaussian σ))) =
      (∏ i, circularGaussianDensity (gaussianRowActionVariance σ (a i)) (u i)) *
        ∫⁻ x, F (fun i ↦ gaussianRowAtAction (a i) (u i) (x i))
        ∂Measure.pi (fun i ↦ Measure.pi (fun _ : J i ↦ circularGaussian σ)) := by
  let μ (i : I) := Measure.pi (fun _ : RowOffPin (p i) ↦ circularGaussian σ)
  let f (i : I) (y : RowOffPin (p i) → ℂ) :=
    circularGaussianDensity σ (u i - gaussianOffPinAction (a i) (p i) y)
  let G (i : I) := solvedGaussianRow (a i) (p i) (u i)
  let T (i : I) := gaussianRowAtAction (a i) (u i)
  let K (y : ∀ i, RowOffPin (p i) → ℂ) := fun i ↦ G i (y i)
  let L (x : ∀ i, J i → ℂ) := fun i ↦ T i (x i)
  have hf (i : I) : Measurable (f i) := (measurable_circularGaussianDensity σ).comp
    (measurable_const.sub (continuous_gaussianOffPinAction (a i) (p i)).measurable)
  have hG (i : I) : Measurable (G i) :=
    ((continuous_solvedGaussianRow (a i) (p i)).comp (continuous_const.prodMk continuous_id)).measurable
  have hT (i : I) : Measurable (T i) :=
    ((continuous_gaussianRowAtAction (a i)).comp (continuous_const.prodMk continuous_id)).measurable
  have hK : Measurable K := measurable_pi_iff.mpr fun i ↦ (hG i).comp (measurable_pi_apply i)
  have hL : Measurable L := measurable_pi_iff.mpr fun i ↦ (hT i).comp (measurable_pi_apply i)
  have h_prod : Measurable (fun y : ∀ i, RowOffPin (p i) → ℂ ↦ ∏ i, f i (y i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
  let (i : I) : IsFiniteMeasure ((μ i).withDensity (f i)) := by
    apply isFiniteMeasure_withDensity
    apply ne_of_lt
    have hb (y : RowOffPin (p i) → ℂ) : f i y ≤ ENNReal.ofReal (circularGaussianDensityReal σ 0) := by
      dsimp only [f]
      rw [circularGaussianDensity_eq_ofReal hσ]
      exact ENNReal.ofReal_le_ofReal (circularGaussianDensityReal_le_at_zero _ _)
    exact (lintegral_mono hb).trans_lt (by simp)
  let (i : I) : SigmaFinite (((μ i).withDensity (f i)).map (G i)) :=
    @IsFiniteMeasure.toSigmaFinite _ _ _ (isFiniteMeasure_map _ _)
  change (∫⁻ y, (∏ i, f i (y i)) * F (K y) ∂Measure.pi μ) = _
  have hFK : Measurable (fun y ↦ F (K y)) := hF.comp hK
  have hWD :
      (∫⁻ y, F (K y) ∂(Measure.pi μ).withDensity (fun y ↦ ∏ i, f i (y i))) =
        (∫⁻ y, (∏ i, f i (y i)) * F (K y) ∂Measure.pi μ) :=
    lintegral_withDensity_eq_lintegral_mul _ h_prod hFK
  rw [← hWD, pi_withDensity_coordinate_product μ f hf, ← lintegral_map hF hK]
  have hMap : (Measure.pi (fun i ↦ (μ i).withDensity (f i))).map K =
      Measure.pi (fun i ↦ pinnedGaussianRowMeasure σ (a i) (p i) (u i)) :=
    Measure.pi_map_pi (fun i ↦ (hG i).aemeasurable)
  rw [hMap, pi_pinnedGaussianRowMeasure_eq hσ a p ha u, lintegral_smul_measure]
  change _ • (∫⁻ x, F x ∂(Measure.pi (fun i ↦ Measure.pi
    (fun _ : J i ↦ circularGaussian σ))).map L) = _
  rw [lintegral_map hF hL]
  rfl

end NHBandPoisson
