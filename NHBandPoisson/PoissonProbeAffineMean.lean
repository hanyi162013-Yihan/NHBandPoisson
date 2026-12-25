module

public import NHBandPoisson.PoissonProbeGaussianScale

/-! Regression estimates for affine row actions. The cost of conditioning
at a different point is absorbed by the Gaussian marked weight. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

def probeRowProjection (a d : J → ℂ) : ℂ :=
  (∑ j, d j * conj (a j)) / ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ)

def probeAffineMean (σ : ℝ≥0) (d : J → ℂ) (c : ℂ) :=
  ∫ x, ‖gaussianRowAction d x + c‖ ∂probeGaussianLaw J σ

theorem probeAffineMean_nonneg (σ : ℝ≥0) (d : J → ℂ) (c : ℂ) :
    0 ≤ probeAffineMean σ d c := integral_nonneg (fun _ ↦ norm_nonneg _)

theorem probeRowProjection_le (σ : ℝ≥0) (a d : J → ℂ) :
    ‖probeRowProjection a d‖ * probeGaussianScale σ a ≤ probeGaussianScale σ d := by
  have h : ‖∑ j, d j * conj (a j)‖ ≤ gaussianRowNorm d * gaussianRowNorm a := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul,Complex.norm_conj]
    have h' := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ ‖d j‖) (fun j ↦ ‖a j‖)
    simpa only [← gaussianRowNorm_sq,Real.sqrt_sq (gaussianRowNorm_nonneg _)] using h'
  rw [probeGaussianScale_eq,probeGaussianScale_eq,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [probeRowProjection,norm_div,Complex.norm_real,← gaussianRowNorm_sq,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  rcases (gaussianRowNorm_nonneg a).eq_or_lt with ha|ha
  · rw [← ha,mul_zero]
    exact gaussianRowNorm_nonneg _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h ha.le

theorem probeAffineMean_bounds (σ : ℝ≥0) (d : J → ℂ) (c : ℂ) :
    ‖c‖ ≤ probeAffineMean σ d c ∧
    probeGaussianScale σ d * probeGaussianUnitMean ≤ 2 * probeAffineMean σ d c ∧
    probeAffineMean σ d c ≤ probeGaussianScale σ d * probeGaussianUnitMean + ‖c‖ := by
  let μ := probeGaussianLaw J σ
  have hi : Integrable (gaussianRowAction d) μ :=
    (memLp_two_gaussianRowAction σ d).integrable (by norm_num)
  have hj : Integrable (fun x ↦ gaussianRowAction d x + c) μ := hi.add (integrable_const c)
  have hc : ‖c‖ ≤ probeAffineMean σ d c := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun x ↦ gaussianRowAction d x + c)
    rw [integral_add hi (integrable_const _),integral_gaussianRowAction,integral_const,
      probReal_univ,one_smul,zero_add] at h
    exact h
  rw [← integral_norm_probeGaussianAction]
  refine ⟨hc,?_,?_⟩
  · calc
      _ ≤ ∫ x, ‖gaussianRowAction d x + c‖ + ‖c‖ ∂μ := by
        refine integral_mono hi.norm (hj.norm.add (integrable_const _)) ?_
        intro x
        change ‖gaussianRowAction d x‖ ≤ ‖gaussianRowAction d x+c‖+‖c‖
        simpa using norm_sub_le (gaussianRowAction d x+c) c
      _ = probeAffineMean σ d c + ‖c‖ := by
        rw [integral_add hj.norm (integrable_const _),integral_const,probReal_univ,one_smul]
        rfl
      _ ≤ _ := by linarith
  · calc
      _ ≤ ∫ x, ‖gaussianRowAction d x‖ + ‖c‖ ∂μ :=
        integral_mono hj.norm (hi.norm.add (integrable_const _)) (fun x ↦ norm_add_le _ _)
      _ = _ := by rw [integral_add hi.norm (integrable_const _),integral_const,probReal_univ,one_smul]

theorem probeRowAction_regression (a d : J → ℂ) (z : ℂ) (x : J → ℂ) :
    gaussianRowAction d (gaussianRowAtAction a z x) =
      gaussianRowAction d x + probeRowProjection a d * (z - gaussianRowAction a x) := by
  rw [gaussianRowAction_atAction]
  change gaussianRowAction (fun j ↦ d j - probeRowProjection a d * a j) x +
    probeRowProjection a d * z = _
  simp only [gaussianRowAction,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  ring

end NHBandPoisson

