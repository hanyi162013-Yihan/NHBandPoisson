module

public import NHBandPoisson.CrossoverArcWeightedRootArea
public import NHBandPoisson.CircularGaussian

/-! Gaussian averaging of weighted affine simple roots, with
the exact scalar coarea multiplier kept inside the integral. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem lintegral_crossoverArc_weighted_affine_gaussian_root_area {a b : ℂ→ℂ}
    (ha : AnalyticOnNhd ℂ a univ) (hb : AnalyticOnNhd ℂ b univ)
    {U : Set ℂ} (hU : MeasurableSet U) (g : ℂ × ℂ→ℝ≥0∞) (hg : Measurable g)
    {σ : ℝ≥0} (hσ : 0<σ) :
    let T (z : ℂ) := -b z/a z
    let R (d : ℂ) := {z : ℂ | z∈U ∧ a z≠0 ∧ d*a z+b z=0 ∧ d*deriv a z+deriv b z≠0}
    (∫⁻ d,∑' z : R d,g (d,z) ∂circularGaussian σ)=
      ∫⁻ z in U ∩ {z | a z≠0},circularGaussianDensity σ (T z)*
        (ENNReal.ofReal (‖(T z*deriv a z+deriv b z)/a z‖^2)*g (T z,z)) := by
  intro T R
  let D := circularGaussianDensity σ
  let G (x : ℂ × ℂ) := D x.1*g x
  have hD : Measurable D := measurable_circularGaussianDensity σ
  have hG : Measurable G := (hD.comp measurable_fst).mul hg
  have hSum := (crossoverArc_weighted_affine_holomorphic_root_area ha hb hU g hg).1
  have hArea := (crossoverArc_weighted_affine_holomorphic_root_area ha hb hU G hG).2
  rw [circularGaussian_eq_withDensity hσ.ne',lintegral_withDensity_eq_lintegral_mul _ hD hSum]
  calc
    _ = ∫⁻ d,∑' z : R d,G (d,z) := by
      apply lintegral_congr
      intro d
      unfold G
      exact ENNReal.tsum_mul_left.symm
    _ = _ := by
      rw [hArea]
      apply lintegral_congr
      intro z
      unfold G
      ring

theorem lintegral_crossoverArc_weighted_affine_gaussian_root_le {a b : ℂ→ℂ}
    (ha : AnalyticOnNhd ℂ a univ) (hb : AnalyticOnNhd ℂ b univ)
    {U : Set ℂ} (hU : MeasurableSet U) (g : ℂ × ℂ→ℝ≥0∞) (hg : Measurable g)
    {σ : ℝ≥0} (hσ : 0<σ) {M : ℝ≥0∞}
    (h : ∀ z∈U, a z≠0 →
      let t := -b z/a z
      ENNReal.ofReal (‖(t*deriv a z+deriv b z)/a z‖^2)*g (t,z)≤M) :
    (∫⁻ d,∑' z : {z : ℂ | z∈U ∧ a z≠0 ∧ d*a z+b z=0 ∧ d*deriv a z+deriv b z≠0},
      g (d,z) ∂circularGaussian σ)≤
      ENNReal.ofReal (circularGaussianDensityReal σ 0)*M*volume U := by
  rw [lintegral_crossoverArc_weighted_affine_gaussian_root_area ha hb hU g hg hσ]
  let C := ENNReal.ofReal (circularGaussianDensityReal σ 0)
  have hC (v : ℂ) : circularGaussianDensity σ v≤C := by
    rw [circularGaussianDensity_eq_ofReal hσ]
    exact ENNReal.ofReal_le_ofReal (circularGaussianDensityReal_le_at_zero _ _)
  have hV : MeasurableSet (U∩{z | a z≠0}) :=
    hU.inter ((measurableSet_eq_fun (continuousOn_univ.mp ha.continuousOn).measurable measurable_const).compl)
  calc
    _ ≤ ∫⁻ _z in U∩{z | a z≠0},C*M := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hV] with z hz
      exact mul_le_mul' (hC _) (h z hz.1 hz.2)
    _ = C*M*volume (U∩{z | a z≠0}) := by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)

end NHBandPoisson
