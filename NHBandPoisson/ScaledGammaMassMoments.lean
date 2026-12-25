module

public import NHBandPoisson.UnitExponentialRadialLaw
public import NHBandPoisson.GammaCenteredFourthMoment

/-! Moments of the gamma mass after dividing by its mean. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

theorem measurePreserving_scaledGammaMass (n : ℕ) :
    MeasurePreserving (fun x : ℝ ↦ x / (((n + 1 : ℕ) : ℝ))) (gammaMeasure (n + 1) 1) (scaledGammaMassLaw n) :=
  ⟨measurable_id.div_const _, rfl⟩

theorem ae_scaledGammaMassLaw_pos (n : ℕ) : ∀ᵐ x ∂scaledGammaMassLaw n, 0 < x := by
  have hScale : Measurable (fun r : ℝ ↦ r / (((n + 1 : ℕ) : ℝ))) := measurable_id.div_const _
  rw [scaledGammaMassLaw, ← standardGaussianBlockMass_map n,
    Measure.map_map hScale continuous_directionLengthSq.measurable]
  have hM : Measurable (fun v : Fin (n + 1) → ℂ ↦ directionLengthSq v / (((n + 1 : ℕ) : ℝ))) :=
    continuous_directionLengthSq.measurable.div_const _
  apply (ae_map_iff hM.aemeasurable measurableSet_Ioi).mpr
  let j : Fin (n + 1) := 0
  filter_upwards [ae_circularGaussianPi_coordinate_ne_zero j (σ := 1 / 2) (by norm_num)] with v hv
  apply div_pos _ (by positivity)
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)).trans_le
    (Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

theorem integrable_scaledGammaMassLaw_pow (n k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (scaledGammaMassLaw n) := by
  let w := (((n + 1 : ℕ) : ℝ))
  have h := ((measurePreserving_scaledGammaMass n).integrable_comp
    ((measurable_id.pow_const k).aestronglyMeasurable)).mp
  apply h
  change Integrable (fun x : ℝ ↦ (x / w) ^ k) (gammaMeasure (n + 1) 1)
  simp_rw [div_pow]
  exact (integrable_gammaNatShape_pow n k).div_const _

theorem integral_scaledGammaMassLaw_sq (n : ℕ) :
    (∫ x : ℝ, x ^ 2 ∂scaledGammaMassLaw n) = 1 + ((((n + 1 : ℕ) : ℝ)))⁻¹ := by
  let w := (((n + 1 : ℕ) : ℝ))
  have hw : 0 < w := by dsimp [w]; positivity
  change (∫ x : ℝ, x ^ 2 ∂(gammaMeasure (n + 1) 1).map (fun t : ℝ ↦ t / w)) = 1 + w⁻¹
  have hScale : Measurable (fun r : ℝ ↦ r / w) := measurable_id.div_const _
  have hPow : Measurable (fun r : ℝ ↦ r ^ 2) := measurable_id.pow_const _
  rw [integral_map hScale.aemeasurable hPow.aestronglyMeasurable]
  simp only [div_pow, integral_div, integral_gammaNatShape_sq]
  change w * (w + 1) / w ^ 2 = 1 + w⁻¹
  field_simp

theorem scaledMass_centeredFourth_identity {w : ℝ} (hw : w ≠ 0) (x : ℝ) :
    (x / w - 1) ^ 4 = (x - w) ^ 4 / w ^ 4 := by
  rw [← div_pow, sub_div, div_self hw]

theorem integrable_scaledGammaMassLaw_centered_four (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x - 1) ^ 4) (scaledGammaMassLaw n) := by
  let w := (((n + 1 : ℕ) : ℝ))
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have h := ((measurePreserving_scaledGammaMass n).integrable_comp
    (((measurable_id.sub_const 1).pow_const 4).aestronglyMeasurable)).mp
  apply h
  change Integrable (fun x : ℝ ↦ (x / w - 1) ^ 4) (gammaMeasure (n + 1) 1)
  simp_rw [scaledMass_centeredFourth_identity hw]
  exact (integrable_gammaNatShape_centered_four n).div_const _

theorem integral_scaledGammaMassLaw_centered_four (n : ℕ) :
    let w := (((n + 1 : ℕ) : ℝ))
    (∫ x : ℝ, (x - 1) ^ 4 ∂scaledGammaMassLaw n) = (3 * w ^ 2 + 6 * w) / w ^ 4 := by
  intro w
  have hw : w ≠ 0 := by dsimp [w]; positivity
  change (∫ x : ℝ, (x - 1) ^ 4 ∂(gammaMeasure (n + 1) 1).map (fun t : ℝ ↦ t / w)) = _
  have hScale : Measurable (fun r : ℝ ↦ r / w) := measurable_id.div_const _
  have hPow : Measurable (fun r : ℝ ↦ (r - 1) ^ 4) := (measurable_id.sub_const _).pow_const _
  rw [integral_map hScale.aemeasurable hPow.aestronglyMeasurable]
  simp only [scaledMass_centeredFourth_identity hw, integral_div]
  exact congrArg (fun t : ℝ ↦ t / w ^ 4) (integral_gammaNatShape_centered_four n)

end NHBandPoisson
