module

public import NHBandPoisson.EntryDensity
public import NHBandPoisson.ProductGaussianSlices

/-! The exact likelihood ratio of a translated circular Gaussian and of
independent finite arrays of such variables. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

def circularGaussianShiftLikelihood (σ : ℝ≥0) (a z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((‖z‖^2-‖z+a‖^2)/(2*(σ:ℝ))))

theorem measurable_circularGaussianShiftLikelihood (σ : ℝ≥0) (a : ℂ) :
    Measurable (circularGaussianShiftLikelihood σ a) :=
  (Real.continuous_exp.comp (((continuous_norm.pow 2).sub
      ((continuous_norm.comp (continuous_id.add continuous_const)).pow 2)).div_const _)).measurable.ennreal_ofReal

theorem circularGaussianDensity_mul_shiftLikelihood {σ : ℝ≥0} (hσ : 0 < σ) (a z : ℂ) :
    circularGaussianDensity σ z*circularGaussianShiftLikelihood σ a z =
      circularGaussianDensity σ (z+a) := by
  rw [circularGaussianDensity_eq_radial hσ, circularGaussianDensity_eq_radial hσ,
    circularGaussianShiftLikelihood, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  rw [show -‖z‖^2/(2*(σ:ℝ))+(‖z‖^2-‖z+a‖^2)/(2*(σ:ℝ)) =
    -‖z+a‖^2/(2*(σ:ℝ)) by ring]

theorem map_circularGaussian_sub_eq_withDensity {σ : ℝ≥0} (hσ : 0 < σ) (a : ℂ) :
    (circularGaussian σ).map (fun z ↦ z-a) =
      (circularGaussian σ).withDensity (circularGaussianShiftLikelihood σ a) := by
  ext s hs
  let F : ℂ→ℝ≥0∞ := s.indicator 1
  have hF : Measurable F := measurable_const.indicator hs
  have hSub : Measurable (fun z : ℂ ↦ z-a) := measurable_id.sub measurable_const
  have hT : Measurable (fun z ↦ F (z-a)) := hF.comp hSub
  have hp := measurable_circularGaussianDensity σ
  have hL := measurable_circularGaussianShiftLikelihood σ a
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ z, F z ∂(circularGaussian σ).map (fun z ↦ z-a)) =
    ∫⁻ z, F z ∂(circularGaussian σ).withDensity (circularGaussianShiftLikelihood σ a)
  rw [lintegral_map hF hSub, lintegral_withDensity_eq_lintegral_mul _ hL hF,
    circularGaussian_eq_withDensity hσ.ne', lintegral_withDensity_eq_lintegral_mul _ hp hT,
    lintegral_withDensity_eq_lintegral_mul _ hp (hL.mul hF)]
  let G (z : ℂ) := circularGaussianDensity σ (z+a)*F z
  have hG : Measurable G := (hp.comp (measurable_id.add measurable_const)).mul hF
  have hAdd := (measurePreserving_add_right (volume : Measure ℂ) (-a)).lintegral_comp hG
  refine (lintegral_congr (fun z ↦ ?_)).trans (hAdd.trans (lintegral_congr (fun z ↦ ?_)))
  · change circularGaussianDensity σ z*F (z-a)=circularGaussianDensity σ (z + -a + a)*F (z + -a)
    rw [← sub_eq_add_neg, sub_add_cancel]
  · change circularGaussianDensity σ (z+a)*F z =
      circularGaussianDensity σ z*(circularGaussianShiftLikelihood σ a z*F z)
    rw [← mul_assoc, circularGaussianDensity_mul_shiftLikelihood hσ]

theorem map_pi_circularGaussian_sub_eq_withDensity {I : Type*} [Fintype I]
    {σ : ℝ≥0} (hσ : 0 < σ) (a : I → ℂ) :
    (Measure.pi (fun _ : I ↦ circularGaussian σ)).map (fun z : I→ℂ ↦ z-a) =
      (Measure.pi (fun _ : I ↦ circularGaussian σ)).withDensity
        (fun z ↦ ∏ i, circularGaussianShiftLikelihood σ (a i) (z i)) := by
  let ν := circularGaussian σ
  let f (i : I) := circularGaussianShiftLikelihood σ (a i)
  have hf (i : I) : Measurable (f i) := measurable_circularGaussianShiftLikelihood σ (a i)
  have hMap (i : I) : ν.map (fun z ↦ z-a i)=ν.withDensity (f i) :=
    map_circularGaussian_sub_eq_withDensity hσ (a i)
  let (i : I) : IsFiniteMeasure (ν.withDensity (f i)) := by
    rw [← hMap i]
    infer_instance
  rw [pi_withDensity_coordinate_product (fun _ : I ↦ ν) f hf]
  let g (i : I) (z : ℂ) := z-a i
  have hg (i : I) : MeasurePreserving (g i) ν (ν.withDensity (f i)) :=
    ⟨measurable_id.sub measurable_const, hMap i⟩
  exact (measurePreserving_pi (fun _ : I ↦ ν)
    (fun i ↦ ν.withDensity (f i)) hg).map_eq

end NHBandPoisson
