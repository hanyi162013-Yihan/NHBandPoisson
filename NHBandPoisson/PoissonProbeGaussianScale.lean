module

public import NHBandPoisson.GaussianPencilGate
public import NHBandPoisson.GaussianRowConditionNorm
public import NHBandPoisson.GaussianAffineRootWeight
public import NHBandPoisson.PencilGaussianLogMoments

/-! Scalar normalization of an arbitrary Gaussian row action. The same
scale is used for a first moment and the negative logarithmic moment
of the shifted denominator in Section 7.2, Step 3. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

abbrev probeGaussianLaw (J : Type*) [Fintype J] (σ : ℝ≥0) :=
  Measure.pi (fun _ : J ↦ circularGaussian σ)

def probeGaussianScale (σ : ℝ≥0) (a : J → ℂ) :=
  Real.sqrt (2 * (gaussianRowActionVariance σ a : ℝ))

theorem probeGaussianScale_nonneg (σ : ℝ≥0) (a : J → ℂ) :
    0 ≤ probeGaussianScale σ a := Real.sqrt_nonneg _

theorem probeGaussianScale_sq (σ : ℝ≥0) (a : J → ℂ) :
    (probeGaussianScale σ a) ^ 2 = 2 * (gaussianRowActionVariance σ a : ℝ) :=
  Real.sq_sqrt (by positivity)

theorem probeGaussianScale_eq (σ : ℝ≥0) (a : J → ℂ) :
    probeGaussianScale σ a = Real.sqrt (2 * (σ:ℝ)) * gaussianRowNorm a := by
  apply (sq_eq_sq₀ (probeGaussianScale_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (gaussianRowNorm_nonneg _))).mp
  rw [probeGaussianScale_sq,mul_pow,Real.sq_sqrt (by positivity),gaussianRowNorm_sq]
  simp only [gaussianRowActionVariance,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_pow,
    coe_nnnorm,← Finset.mul_sum,mul_assoc]

def probeGaussianUnitMean : ℝ := ∫ w : ℂ, ‖w‖ ∂circularGaussian (1/2)

theorem probeGaussianUnitMean_pos : 0 < probeGaussianUnitMean := by
  have hi : Integrable (fun w : ℂ ↦ ‖w‖) (circularGaussian (1/2)) :=
    ((memLp_two_id_circularGaussian _).integrable (by norm_num)).norm
  apply (integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) hi).mpr
  have hm : 0 < circularGaussian (1/2) {w | ‖(0:ℂ)‖ < ‖w‖} := by
    rw [circularGaussian_measure_norm_gt (by norm_num)]
    positivity
  exact hm.trans_le (measure_mono fun w hw ↦
    (show 0 < ‖w‖ from (norm_nonneg (0:ℂ)).trans_lt hw).ne')

theorem map_probeGaussianScale (σ : ℝ≥0) (a : J → ℂ) :
    (circularGaussian (1/2)).map (fun w : ℂ ↦ (probeGaussianScale σ a : ℂ) * w) =
      (probeGaussianLaw J σ).map (gaussianRowAction a) := by
  rw [circularGaussian_map_real_mul,map_gaussianRowAction_circularGaussian]
  congr 1
  apply NNReal.coe_injective
  change probeGaussianScale σ a ^ 2 * (1/2) = _
  rw [probeGaussianScale_sq]
  ring

theorem integral_norm_probeGaussianAction (σ : ℝ≥0) (a : J → ℂ) :
    (∫ x, ‖gaussianRowAction a x‖ ∂probeGaussianLaw J σ) =
      probeGaussianScale σ a * probeGaussianUnitMean := by
  have h := congrArg (fun μ : Measure ℂ ↦ ∫ w, ‖w‖ ∂μ) (map_probeGaussianScale σ a)
  rw [integral_map (by fun_prop) (by fun_prop),integral_map
    (continuous_gaussianRowAction a).measurable.aemeasurable (by fun_prop)] at h
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (probeGaussianScale_nonneg _ _),integral_const_mul] at h
  exact h.symm

theorem lintegral_probeGaussian_negativeLog (σ : ℝ≥0) (a : J → ℂ)
    (ha : 0 < probeGaussianScale σ a) (z : ℂ) :
    (∫⁻ x, negativeLogNorm ((gaussianRowAction a x - z) / (probeGaussianScale σ a : ℂ))
      ∂probeGaussianLaw J σ) ≤ ENNReal.ofReal 3 := by
  let r := probeGaussianScale σ a
  let f (w : ℂ) := negativeLogNorm ((w-z)/(r:ℂ))
  have hf : Measurable f := measurable_negativeLogNorm.comp
    ((measurable_id.sub_const z).div_const _)
  change (∫⁻ x, f (gaussianRowAction a x) ∂probeGaussianLaw J σ) ≤ _
  rw [← lintegral_map hf (continuous_gaussianRowAction a).measurable,
    ← map_probeGaussianScale,lintegral_map hf (by fun_prop)]
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have he (w : ℂ) : f ((r:ℂ) * w) = negativeLogNorm (w - z / (r:ℂ)) := by
    unfold f
    rw [sub_div,mul_div_cancel_left₀ _ hr]
  simp_rw [show probeGaussianScale σ a = r from rfl,he]
  refine (lintegral_negativeLogNorm_gaussian_sub_le (by norm_num : (0:ℝ≥0)<1/2) _).trans_eq ?_
  norm_num [gaussianNegativeLogBound]

end NHBandPoisson

