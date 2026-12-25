module

public import NHBandPoisson.SpherePairGaussianReadout

/-! The exact same-row scaled shares are the two numerator squares
normalized by the same squared Gaussian norm per coordinate. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate

namespace NHBandPoisson

def scaleCoordinatePair (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (c * p.1, c * p.2)

theorem continuous_scaleCoordinatePair (c : ℝ) : Continuous (scaleCoordinatePair c) :=
  (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)

def divideCoordinatePair (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (p.1.1 / p.2, p.1.2 / p.2)

theorem measurable_divideCoordinatePair : Measurable divideCoordinatePair :=
  ((measurable_fst.comp measurable_fst).div measurable_snd).prodMk
    ((measurable_snd.comp measurable_fst).div measurable_snd)

private theorem norm_sq_sqrt_inv_real_mul {d : ℝ} (hd : 0 ≤ d) (z : ℂ) :
    ‖((Real.sqrt d)⁻¹ : ℝ) * z‖ ^ 2 = ‖z‖ ^ 2 / d := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt hd, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 1300000 in
theorem scale_sphereCoordinateProjectionSharePair_normalized_eq_divide (r : ℕ)
    (a x : Fin (r + 1) → ℂ) :
    scaleCoordinatePair (r + 1 : ℕ) (sphereCoordinateProjectionSharePair a (normalizedGaussianDirection x)) =
      divideCoordinatePair (sphereCoordinateProjectionSharePair a x, gaussianDirectionAverage x) := by
  let d := directionLengthSq x
  let t := (Real.sqrt d)⁻¹
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hLinear : ∑ j, conj (a j) * normalizedGaussianDirection x j =
      (t : ℂ) * ∑ j, conj (a j) * x j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change conj (a j) * ((t : ℂ) * x j) = _
    ring
  have hScale (z : ℝ) : (r + 1 : ℕ) * (z / d) = z / (d / (r + 1 : ℕ)) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  apply Prod.ext
  · change (r + 1 : ℕ) * ‖(t : ℂ) * x 0‖ ^ 2 = ‖x 0‖ ^ 2 / (d / (r + 1 : ℕ))
    rw [show ‖(t : ℂ) * x 0‖ ^ 2 = ‖x 0‖ ^ 2 / d from norm_sq_sqrt_inv_real_mul hd _, hScale]
  · change (r + 1 : ℕ) * ‖∑ j, conj (a j) * normalizedGaussianDirection x j‖ ^ 2 =
      ‖∑ j, conj (a j) * x j‖ ^ 2 / (d / (r + 1 : ℕ))
    rw [hLinear, show ‖(t : ℂ) * (∑ j, conj (a j) * x j)‖ ^ 2 = _ from norm_sq_sqrt_inv_real_mul hd _, hScale]

def scaledUnitaryCoordinateSharePair (n : ℕ) (v w : Fin (n + 2) → ℂ) (i : Fin (n + 2)) :
    ComplexUnitary (Fin (n + 2)) → ℝ × ℝ :=
  scaleCoordinatePair (n + 2 : ℕ) ∘ unitaryRotatedCoordinateSharePair v w i

theorem measurable_scaledUnitaryCoordinateSharePair (n : ℕ) (v w : Fin (n + 2) → ℂ) (i : Fin (n + 2)) :
    Measurable (scaledUnitaryCoordinateSharePair n v w i) :=
  (continuous_scaleCoordinatePair _).measurable.comp (continuous_unitaryRotatedCoordinateSharePair v w i).measurable

set_option maxHeartbeats 1700000 in
theorem exists_map_scaledUnitaryCoordinateSharePair_eq_gaussian (n : ℕ) {v w : Fin (n + 2) → ℂ}
    (hv : directionLengthSq v = 1) (i : Fin (n + 2)) :
    ∃ a : Fin (n + 2) → ℂ, directionLengthSq a = directionLengthSq w ∧
      a 0 = ∑ j, conj (v j) * w j ∧
      (complexUnitaryHaar (Fin (n + 2))).map (scaledUnitaryCoordinateSharePair n v w i) =
        (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))).map
          (fun x ↦ divideCoordinatePair (sphereCoordinateProjectionSharePair a x, gaussianDirectionAverage x)) := by
  obtain ⟨a, ha, h0, hMap⟩ := exists_map_unitaryRotatedCoordinateSharePair_eq_sphere (n + 1) (w := w) hv i
  refine ⟨a, ha, h0, ?_⟩
  let R := scaleCoordinatePair (n + 2 : ℕ)
  have hR : Measurable R := (continuous_scaleCoordinatePair _).measurable
  have hA : Measurable (sphereCoordinateProjectionSharePair a) := (continuous_sphereCoordinateProjectionSharePair a).measurable
  unfold scaledUnitaryCoordinateSharePair
  rw [← Measure.map_map hR (continuous_unitaryRotatedCoordinateSharePair v w i).measurable, hMap,
    Measure.map_map hR hA, kernelSphereLaw, Measure.map_map (hR.comp hA) measurable_normalizedGaussianDirection]
  congr 1
  funext x
  exact scale_sphereCoordinateProjectionSharePair_normalized_eq_divide (n + 1) a x

end NHBandPoisson
