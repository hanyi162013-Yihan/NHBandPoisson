module

public import NHBandPoisson.SphericalShareParticipationConcentration
public import NHBandPoisson.GaussianBlockPolarLaw

/-! Normalized exponential shares are independent of their sample
mean. The sample mean is a gamma mass divided by its width. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory

namespace NHBandPoisson

def scaledGammaMassLaw (n : ℕ) : Measure ℝ :=
  (gammaMeasure (n + 1) 1).map (fun r ↦ r / (((n + 1 : ℕ) : ℝ)))

instance (n : ℕ) : IsProbabilityMeasure (scaledGammaMassLaw n) := by
  let : IsProbabilityMeasure (gammaMeasure (n + 1) 1) := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.div_const _).aemeasurable).mpr inferInstance

theorem map_unitExpSample_normalize_and_mean (n : ℕ) :
    (unitExpSample (n + 1)).map (fun x ↦ (normalizeCoordinateWeights x, powerAverage 1 x)) =
      (sphericalCoordinateShareLaw (n + 1)).prod (scaledGammaMassLaw n) := by
  let I := Fin (n + 1)
  let : IsProbabilityMeasure (gammaMeasure (n + 1) 1) := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let w : ℝ := ((n + 1 : ℕ) : ℝ)
  let μ := Measure.pi fun _ : I ↦ circularGaussian (1 / 2)
  let f := squaredDirectionShares (I := I)
  let P (x : I → ℝ) := (normalizeCoordinateWeights x, powerAverage 1 x)
  let Q (v : I → ℂ) := (normalizedGaussianDirection v, directionLengthSq v)
  let a (t : ℝ) := t / w
  let T := Prod.map f a
  have hf : Measurable f := measurable_squaredDirectionShares
  have hP : Measurable P := (measurable_normalizeCoordinateWeights _).prodMk (measurable_powerAverage _ _)
  have hQ : Measurable Q := measurable_normalizedGaussianDirection.prodMk continuous_directionLengthSq.measurable
  have ha : Measurable a := measurable_id.div_const _
  have hT : Measurable T := hf.prodMap ha
  have hEq : P ∘ f = T ∘ Q := by
    funext v
    apply Prod.ext
    · exact funext fun j ↦ (squaredDirectionShares_normalizedGaussianDirection v j).symm
    · change (∑ j : I, (‖v j‖ ^ 2) ^ (1 : ℕ)) / w = (∑ j : I, ‖v j‖ ^ 2) / w
      simp only [pow_one]
  change (unitExpSample (n + 1)).map P = _
  rw [← map_standardGaussianSquaredCoordinates_unitExpSample (n + 1),
    Measure.map_map hP hf, hEq, ← Measure.map_map hT hQ]
  change (μ.map Q).map T = _
  rw [map_standardGaussianDirection_mass n, ← Measure.map_prod_map _ _ hf ha]
  rfl

theorem map_unitExpSample_mean (n : ℕ) :
    (unitExpSample (n + 1)).map (powerAverage 1) = scaledGammaMassLaw n := by
  have h := congrArg (Measure.map Prod.snd) (map_unitExpSample_normalize_and_mean n)
  rw [Measure.map_map measurable_snd ((measurable_normalizeCoordinateWeights _).prodMk
    (measurable_powerAverage _ _)), Measure.map_snd_prod] at h
  simpa only [measure_univ, one_smul, Function.comp_def] using h

theorem indepFun_unitExpSample_normalize_and_mean (n : ℕ) :
    IndepFun (normalizeCoordinateWeights (W := n + 1)) (powerAverage 1) (unitExpSample (n + 1)) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (measurable_normalizeCoordinateWeights _).aemeasurable
    (measurable_powerAverage _ _).aemeasurable).mpr
  rw [← sphericalCoordinateShareLaw_eq_map_unitExpSample, map_unitExpSample_mean]
  exact map_unitExpSample_normalize_and_mean n

end NHBandPoisson
