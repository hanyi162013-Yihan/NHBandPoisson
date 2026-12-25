module

public import NHBandPoisson.CanonicalPairedGaussianDirection

/-! The finite-width joint law after Haar rotation is a measurable
kernel of the squared overlap alone. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate

namespace NHBandPoisson

def canonicalScaledPairedGaussianShare (n : ℕ) (r : ℝ) (x : Fin (n + 2) → ℂ) : ℝ × ℝ :=
  divideCoordinatePair (canonicalPairedGaussianNumerators n r x, gaussianDirectionAverage x)

theorem measurable_canonicalScaledPairedGaussianShare (n : ℕ) :
    Measurable (fun a : ℝ × (Fin (n + 2) → ℂ) ↦ canonicalScaledPairedGaussianShare n a.1 a.2) :=
  measurable_divideCoordinatePair.comp ((continuous_canonicalPairedGaussianNumerators n).measurable.prodMk
    ((measurable_gaussianDirectionAverage (n + 2)).comp measurable_snd))

set_option maxHeartbeats 1900000 in
theorem map_scaledUnitaryCoordinateSharePair_eq_canonical (n : ℕ) {v w : Fin (n + 2) → ℂ}
    (hv : directionLengthSq v = 1) (hw : directionLengthSq w = 1) (i : Fin (n + 2)) :
    (complexUnitaryHaar (Fin (n + 2))).map (scaledUnitaryCoordinateSharePair n v w i) =
      (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))).map
        (canonicalScaledPairedGaussianShare n (‖∑ j, conj (v j) * w j‖ ^ 2)) := by
  obtain ⟨a, ha, h0, hMap⟩ := exists_map_scaledUnitaryCoordinateSharePair_eq_gaussian n (w := w) hv i
  let μ := Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))
  let F (x : Fin (n + 2) → ℂ) := (sphereCoordinateProjectionSharePair a x, gaussianDirectionAverage x)
  let G (x : Fin (n + 2) → ℂ) := (canonicalPairedGaussianNumerators n (‖a 0‖ ^ 2) x, gaussianDirectionAverage x)
  have hF : Measurable F := (continuous_sphereCoordinateProjectionSharePair a).measurable.prodMk
    (measurable_gaussianDirectionAverage (n + 2))
  have hG : Measurable G := ((continuous_canonicalPairedGaussianNumerators n).measurable.comp
    (measurable_const.prodMk measurable_id)).prodMk (measurable_gaussianDirectionAverage (n + 2))
  rw [hMap]
  change μ.map (divideCoordinatePair ∘ F) = _
  rw [← Measure.map_map measurable_divideCoordinatePair hF,
    show μ.map F = μ.map G from map_pairedGaussianNumerators_and_average_eq_canonical n _ (ha.trans hw),
    Measure.map_map measurable_divideCoordinatePair hG]
  simp only [G, h0, Function.comp_def]
  rfl

end NHBandPoisson
