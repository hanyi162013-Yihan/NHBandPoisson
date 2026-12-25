module

public import NHBandPoisson.PoissonBoundedGaussianTranslation

/-! The independent trace component is a circular Gaussian translation
of the unfolded spectral configuration at its exact unfolded variance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped NNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 4100000 in
theorem scaledBandSpectralPointProcessLaw_addTraceShift_eq_randomlyTranslated
    {W L : ℕ} (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M]
    (σ : ℝ≥0) (s : ℝ) (z : ℂ) :
    scaledBandSpectralPointProcessLaw (((circularGaussian σ).prod M).map addScalarMatrix) s z =
      randomlyTranslatedPlanarLaw (circularGaussianProbability (σ*(s^2).toNNReal))
        (scaledBandSpectralPointProcessLaw M s z) := by
  let C (A : BandMatrix W L) := PlanarVagueMeasure.ofFinite
    (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))
  let U (t : ℂ) := -((s:ℂ)*t)
  let T (p : ℂ × PlanarVagueMeasure) := PlanarVagueMeasure.translate p.1 p.2
  let γ := circularGaussian σ
  have hC : Measurable C := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_orderedEigenvalues.eval (a := j)).sub_const z |>.const_mul (s:ℂ))
  have hU : Measurable U := (measurable_id.const_mul (s:ℂ)).neg
  have hT : Measurable T := (PlanarVagueMeasure.continuous_translate_joint.comp continuous_swap).measurable
  have hShift : Measurable (addScalarMatrix (W := W) (ℓ := L)) :=
    (continuous_addScalarMatrix W L).measurable
  have hPair : Measurable (Prod.map U C) := (hU.comp measurable_fst).prodMk (hC.comp measurable_snd)
  have hLaw : γ.map U = circularGaussian (σ*(s^2).toNNReal) := by
    have hU' : U = (fun t : ℂ ↦ t*((-s:ℝ):ℂ)) := by
      funext t
      simp only [U,Complex.ofReal_neg,mul_comm t,neg_mul]
    rw [hU',circularGaussian_scaled_real_map,neg_sq]
  apply ProbabilityMeasure.toMeasure_injective
  change ((γ.prod M).map addScalarMatrix).map C =
    ((circularGaussian (σ*(s^2).toNNReal)).prod (M.map C)).map T
  rw [← hLaw, Measure.map_map hC hShift, Measure.map_prod_map γ M hU hC, Measure.map_map hT hPair]
  congr 1
  funext p
  change C (addScalarMatrix p) = PlanarVagueMeasure.translate (U p.1) (C p.2)
  have hEq : PlanarVagueMeasure.translate ((s:ℂ)*p.1) (C (addScalarMatrix p)) = C p.2 :=
    translate_scaledSpectralConfiguration_addScalar s z p.1 p.2
  rw [← hEq]
  change C (addScalarMatrix p) =
    PlanarVagueMeasure.translate (-((s:ℂ)*p.1))
      (PlanarVagueMeasure.translate ((s:ℂ)*p.1) (C (addScalarMatrix p)))
  rw [PlanarVagueMeasure.translate_translate,neg_add_cancel,PlanarVagueMeasure.translate_zero]

theorem tendsto_scaledBandSpectralPointProcessLaw_remove_boundedTraceShift
    (W L : ℕ → ℕ) (M : ∀ n, Measure (BandMatrix (W n) (L n)))
    [∀ n, IsProbabilityMeasure (M n)] (σ : ℕ → ℝ≥0) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {C : ℝ} (hBound : ∀ᶠ n in atTop, (s n)^2*(σ n:ℝ) ≤ C)
    (hWeak : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
      (((circularGaussian (σ n)).prod (M n)).map addScalarMatrix) (s n) (z n))
        atTop (𝓝 unitPlanarPoissonLaw)) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (M n) (s n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw) := by
  let P (n : ℕ) := scaledBandSpectralPointProcessLaw (M n) (s n) (z n)
  let v (n : ℕ) := min (σ n*((s n)^2).toNNReal) C.toNNReal
  apply tendsto_planarLaw_of_bounded_gaussianTranslations P v (fun n ↦ min_le_right _ _)
  refine hWeak.congr' ?_
  filter_upwards [hBound] with n hn
  have hV : σ n*((s n)^2).toNNReal ≤ C.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), mul_comm,
      Real.coe_toNNReal _ ((by positivity : 0 ≤ (s n)^2*(σ n:ℝ)).trans hn)]
    exact hn
  rw [show v n = σ n*((s n)^2).toNNReal from min_eq_left hV]
  exact scaledBandSpectralPointProcessLaw_addTraceShift_eq_randomlyTranslated (M n) (σ n) (s n) (z n)

end NHBandPoisson

