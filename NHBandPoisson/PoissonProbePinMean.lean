module

public import NHBandPoisson.PoissonProbeAffineMean

/-! Uniform first-moment comparison under the Gaussian mark. The
coefficient tested by the affine form can be unrelated to the conditioning
coefficient. In particular the two spectral parameters can differ. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

def probeGaussianPinWeight (σ : ℝ≥0) (a : J → ℂ) (z : ℂ) :=
  Real.exp (-(‖z‖ ^ 2 / probeGaussianScale σ a ^ 2))

theorem probeGaussianPinWeight_pos (σ : ℝ≥0) (a : J → ℂ) (z : ℂ) :
    0 < probeGaussianPinWeight σ a z := Real.exp_pos _

theorem probeGaussianPinWeight_le_one (σ : ℝ≥0) (a : J → ℂ) (z : ℂ) :
    probeGaussianPinWeight σ a z ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem probeGaussianPinWeight_mul_norm_le (σ : ℝ≥0) (a : J → ℂ)
    (ha : 0 < probeGaussianScale σ a) (z : ℂ) :
    probeGaussianPinWeight σ a z * ‖z‖ ≤ probeGaussianScale σ a := by
  let t := ‖z‖ / probeGaussianScale σ a
  have h : t ≤ Real.exp (t^2) :=
    le_trans (by nlinarith [sq_nonneg (t-1)]) (Real.add_one_le_exp _)
  rw [probeGaussianPinWeight,← div_pow,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀ ha).mp h

def probePinConstant := 1 + 2 * (probeGaussianUnitMean + 1) / probeGaussianUnitMean

theorem probePinConstant_pos : 0 < probePinConstant := by
  have := probeGaussianUnitMean_pos
  unfold probePinConstant
  positivity

theorem integrable_probePinnedAffine (σ : ℝ≥0) (a d : J → ℂ) (z c : ℂ) :
    Integrable (fun x ↦ gaussianRowAction d (gaussianRowAtAction a z x) + c)
      (probeGaussianLaw J σ) := by
  simp_rw [probeRowAction_regression]
  exact (((memLp_two_gaussianRowAction σ d).integrable (by norm_num)).add
    (((integrable_const z).sub ((memLp_two_gaussianRowAction σ a).integrable
      (by norm_num))).const_mul _)).add (integrable_const c)

theorem probePinnedAffine_mean_le (σ : ℝ≥0) (a d : J → ℂ) (z c : ℂ) :
    (∫ x, ‖gaussianRowAction d (gaussianRowAtAction a z x) + c‖ ∂probeGaussianLaw J σ) ≤
      probeAffineMean σ d c + ‖probeRowProjection a d‖ *
        (probeGaussianScale σ a * probeGaussianUnitMean + ‖z‖) := by
  have hi : Integrable (fun x ↦ ‖gaussianRowAction d x + c‖) (probeGaussianLaw J σ) :=
    ((memLp_two_gaussianRowAffine σ d c).integrable (by norm_num)).norm
  have hj : Integrable (fun x ↦ ‖gaussianRowAction a x + -z‖) (probeGaussianLaw J σ) :=
    ((memLp_two_gaussianRowAffine σ a (-z)).integrable (by norm_num)).norm
  refine (integral_mono (integrable_probePinnedAffine σ a d z c).norm
    (hi.add (hj.const_mul ‖probeRowProjection a d‖)) ?_).trans ?_
  · intro x
    change ‖gaussianRowAction d (gaussianRowAtAction a z x) + c‖ ≤
      ‖gaussianRowAction d x + c‖ + ‖probeRowProjection a d‖ * ‖gaussianRowAction a x + -z‖
    rw [probeRowAction_regression,add_right_comm,← sub_eq_add_neg,norm_sub_rev,← norm_mul]
    exact norm_add_le _ _
  · simp only [Pi.add_apply,integral_add hi (hj.const_mul _),integral_const_mul]
    have h := (probeAffineMean_bounds σ a (-z)).2.2
    rw [norm_neg] at h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem probeGaussian_weighted_affine_le (σ : ℝ≥0) (a d : J → ℂ)
    (ha : 0 < probeGaussianScale σ a) (z c : ℂ) :
    probeGaussianPinWeight σ a z *
      (∫ x, ‖gaussianRowAction d (gaussianRowAtAction a z x) + c‖ ∂probeGaussianLaw J σ) ≤
    probePinConstant * probeAffineMean σ d c := by
  let p := probeGaussianPinWeight σ a z
  let r := probeGaussianScale σ a
  let M := probeAffineMean σ d c
  let k := ‖probeRowProjection a d‖
  have h₀ := probeGaussianUnitMean_pos
  have hp : p ≤ 1 := probeGaussianPinWeight_le_one σ a z
  have hs : p * (r * probeGaussianUnitMean + ‖z‖) ≤ r * (probeGaussianUnitMean + 1) := by
    rw [mul_add,mul_add r,mul_one]
    exact add_le_add (mul_le_of_le_one_left (mul_nonneg ha.le h₀.le) hp)
      (probeGaussianPinWeight_mul_norm_le σ a ha z)
  have hk : k * r ≤ 2 * M / probeGaussianUnitMean :=
    (probeRowProjection_le σ a d).trans ((le_div_iff₀ h₀).mpr (probeAffineMean_bounds σ d c).2.1)
  refine (mul_le_mul_of_nonneg_left (probePinnedAffine_mean_le σ a d z c)
    (probeGaussianPinWeight_pos σ a z).le).trans ?_
  calc
    p * (M + k * (r * probeGaussianUnitMean + ‖z‖)) ≤
        M + k * (r * (probeGaussianUnitMean + 1)) := by
      rw [mul_add,mul_left_comm p k]
      exact add_le_add (mul_le_of_le_one_left (probeAffineMean_nonneg _ _ _) hp)
        (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    _ ≤ M + (2 * M / probeGaussianUnitMean) * (probeGaussianUnitMean + 1) := by
      rw [← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (by positivity))
    _ = probePinConstant * M := by unfold probePinConstant; ring

end NHBandPoisson

