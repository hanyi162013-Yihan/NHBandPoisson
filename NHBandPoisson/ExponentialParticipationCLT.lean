module

public import NHBandPoisson.UnitExponentialScoreCLT

/-! The first-order fluctuation of the normalized participation ratio
is a centered quadratic exponential score of variance four. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

def exponentialParticipationScore (x : ℝ) : ℝ := x ^ 2 - 4 * x + 2

theorem continuous_exponentialParticipationScore : Continuous exponentialParticipationScore := by
  unfold exponentialParticipationScore
  fun_prop

theorem integral_exponentialParticipationScore :
    (∫ x, exponentialParticipationScore x ∂expMeasure 1) = 0 := by
  have hx : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa using integrable_unitExp_pow 1
  have hx₂ := integrable_unitExp_pow 2
  unfold exponentialParticipationScore
  have hAdd := integral_add (hx₂.sub (hx.const_mul 4)) (integrable_const 2)
  have hSub := integral_sub hx₂ (hx.const_mul 4)
  simp only [Pi.add_apply, Pi.sub_apply] at hAdd hSub
  rw [hAdd, hSub, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_unitExp_pow 2, show (∫ x : ℝ, x ∂expMeasure 1) = 1 by simpa using integral_unitExp_pow 1]
  norm_num

theorem exponentialParticipationScore_sq (x : ℝ) :
    exponentialParticipationScore x ^ 2 = x ^ 4 - 8 * x ^ 3 + 20 * x ^ 2 - 16 * x + 4 := by
  unfold exponentialParticipationScore
  ring

theorem integrable_exponentialParticipationScore_sq :
    Integrable (fun x ↦ exponentialParticipationScore x ^ 2) (expMeasure 1) := by
  have hx : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by simpa using integrable_unitExp_pow 1
  simp_rw [exponentialParticipationScore_sq]
  exact ((((integrable_unitExp_pow 4).sub ((integrable_unitExp_pow 3).const_mul 8)).add
    ((integrable_unitExp_pow 2).const_mul 20)).sub (hx.const_mul 16)).add (integrable_const 4)

theorem memLp_exponentialParticipationScore_two : MemLp exponentialParticipationScore 2 (expMeasure 1) :=
  (memLp_two_iff_integrable_sq continuous_exponentialParticipationScore.aestronglyMeasurable).2
    integrable_exponentialParticipationScore_sq

theorem integral_exponentialParticipationScore_sq :
    (∫ x, exponentialParticipationScore x ^ 2 ∂expMeasure 1) = 4 := by
  have hx : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by simpa using integrable_unitExp_pow 1
  have h₁ : Integrable (fun x : ℝ ↦ x ^ 4 - 8 * x ^ 3) (expMeasure 1) :=
    (integrable_unitExp_pow 4).sub ((integrable_unitExp_pow 3).const_mul 8)
  have h₂ : Integrable (fun x : ℝ ↦ x ^ 4 - 8 * x ^ 3 + 20 * x ^ 2) (expMeasure 1) :=
    h₁.add ((integrable_unitExp_pow 2).const_mul 20)
  simp_rw [exponentialParticipationScore_sq]
  have e₄ := integral_add (h₂.sub (hx.const_mul 16)) (integrable_const 4)
  have e₃ := integral_sub h₂ (hx.const_mul 16)
  have e₂ := integral_add h₁ ((integrable_unitExp_pow 2).const_mul 20)
  have e₁ := integral_sub (integrable_unitExp_pow 4) ((integrable_unitExp_pow 3).const_mul 8)
  simp only [Pi.add_apply, Pi.sub_apply] at e₄ e₃ e₂ e₁
  rw [e₄, e₃, e₂, e₁,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_unitExp_pow 4, integral_unitExp_pow 3, integral_unitExp_pow 2,
    show (∫ x : ℝ, x ∂expMeasure 1) = 1 by simpa using integral_unitExp_pow 1]
  norm_num

theorem variance_exponentialParticipationScore :
    variance exponentialParticipationScore (expMeasure 1) = 4 := by
  rw [variance_eq_sub memLp_exponentialParticipationScore_two]
  change (∫ x, exponentialParticipationScore x ^ 2 ∂expMeasure 1) -
    (∫ x, exponentialParticipationScore x ∂expMeasure 1) ^ 2 = 4
  rw [integral_exponentialParticipationScore_sq, integral_exponentialParticipationScore]
  norm_num

def exponentialParticipationLinearFluctuation (W : ℕ) (x : Fin W → ℝ) : ℝ :=
  (Real.sqrt W)⁻¹ * ∑ j, exponentialParticipationScore (x j)

theorem continuous_exponentialParticipationLinearFluctuation (W : ℕ) :
    Continuous (exponentialParticipationLinearFluctuation W) :=
  (continuous_finsetSum _ fun j _ ↦ continuous_exponentialParticipationScore.comp (continuous_apply j)).const_mul _

def exponentialParticipationLinearFluctuationLaw (W : ℕ) : ProbabilityMeasure ℝ :=
  observationLaw (unitExpSample W) (continuous_exponentialParticipationLinearFluctuation W).measurable

def participationGaussianLaw : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 4, inferInstance⟩

theorem tendsto_exponentialParticipationLinearFluctuationLaw :
    Tendsto exponentialParticipationLinearFluctuationLaw atTop (𝓝 participationGaussianLaw) := by
  have hG : unitExpScoreGaussianLaw exponentialParticipationScore = participationGaussianLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change gaussianReal 0 (variance exponentialParticipationScore (expMeasure 1)).toNNReal = gaussianReal 0 4
    rw [variance_exponentialParticipationScore]
    norm_num
  have h := tendsto_unitExpScoreLinearFluctuationLaw exponentialParticipationScore
    continuous_exponentialParticipationScore memLp_exponentialParticipationScore_two integral_exponentialParticipationScore
  rw [hG] at h
  exact h

end NHBandPoisson
