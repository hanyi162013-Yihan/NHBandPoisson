module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The sum of finitely many independent real observations preserves
nonnegative support, adds means, and multiplies Laplace transforms. -/

@[expose] public noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

def finiteIndependentRealSumWithShiftLaw (s : ℝ) (P : ι → ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨Measure.pi (fun i ↦ (P i : Measure ℝ)),inferInstance⟩ : ProbabilityMeasure (ι → ℝ))
    (fun x ↦ s+∑ i, x i)

private theorem measurable_finite_sum_withShift (s : ℝ) :
    Measurable (fun x : ι → ℝ ↦ s+∑ i, x i) :=
  (Finset.measurable_fun_sum Finset.univ (fun i _ ↦ measurable_pi_apply i)).const_add s

theorem ae_finiteIndependentRealSumWithShiftLaw_nonneg {s : ℝ} (hs : 0 ≤ s)
    (P : ι → ProbabilityMeasure ℝ) (hP : ∀ i, ∀ᵐ x ∂(P i : Measure ℝ), 0 ≤ x) :
    ∀ᵐ x ∂(finiteIndependentRealSumWithShiftLaw s P : Measure ℝ), 0 ≤ x := by
  let μ := Measure.pi (fun i ↦ (P i : Measure ℝ))
  let F (x : ι → ℝ) := s+∑ i, x i
  have hA (i : ι) : ∀ᵐ x ∂μ, 0 ≤ x i :=
    (measurePreserving_eval (μ:=fun j ↦ (P j : Measure ℝ)) i).quasiMeasurePreserving.ae (hP i)
  change ∀ᵐ x ∂μ.map F, 0 ≤ x
  refine (ae_map_iff (measurable_finite_sum_withShift s).aemeasurable measurableSet_Ici).mpr ?_
  exact (ae_all_iff.mpr hA).mono fun x hx ↦ add_nonneg hs (Finset.sum_nonneg fun i _ ↦ hx i)

theorem integrable_id_and_mean_finiteIndependentRealSumWithShiftLaw (s : ℝ)
    (P : ι → ProbabilityMeasure ℝ) (hP : ∀ i, Integrable id (P i : Measure ℝ)) :
    let Q := (finiteIndependentRealSumWithShiftLaw s P : Measure ℝ)
    Integrable id Q ∧ (∫ t, t ∂Q) = s+∑ i, ∫ t, t ∂(P i : Measure ℝ) := by
  intro Q
  let μ := Measure.pi (fun i ↦ (P i : Measure ℝ))
  let F (x : ι → ℝ) := s+∑ i, x i
  have hF : Measurable F := measurable_finite_sum_withShift s
  have hM (i : ι) : MeasurePreserving (Function.eval i) μ (P i : Measure ℝ) :=
    measurePreserving_eval (fun j ↦ (P j : Measure ℝ)) i
  have hA (i : ι) : Integrable (fun x : ι → ℝ ↦ x i) μ :=
    (hM i).integrable_comp_of_integrable (hP i)
  have hS : Integrable (fun x : ι → ℝ ↦ ∑ i, x i) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hA i)
  refine ⟨?_,?_⟩
  · change Integrable id (μ.map F)
    rw [integrable_map_measure measurable_id.aestronglyMeasurable hF.aemeasurable]
    exact (integrable_const s).add hS
  · change (∫ t, id t ∂μ.map F) = _
    rw [integral_map hF.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ x, s+(∑ i, x i) ∂μ) = _
    rw [integral_add (integrable_const s) hS,integral_const,probReal_univ,one_smul,
      integral_finsetSum _ (fun i _ ↦ hA i)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have h := integral_map (μ:=μ) (hM i).measurable.aemeasurable
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
    rw [(hM i).map_eq] at h
    exact h.symm

theorem integral_exp_neg_mul_finiteIndependentRealSumWithShiftLaw (s u : ℝ)
    (P : ι → ProbabilityMeasure ℝ) :
    (∫ t, Real.exp (-u*t) ∂(finiteIndependentRealSumWithShiftLaw s P : Measure ℝ)) =
      Real.exp (-u*s)*(∏ i, ∫ t, Real.exp (-u*t) ∂(P i : Measure ℝ)) := by
  let μ := Measure.pi (fun i ↦ (P i : Measure ℝ))
  let F (x : ι → ℝ) := s+∑ i, x i
  let E (x : ℝ) := Real.exp (-u*x)
  have hF : Measurable F := measurable_finite_sum_withShift s
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  change (∫ t, E t ∂μ.map F) = _
  rw [integral_map hF.aemeasurable hE.aestronglyMeasurable]
  have he (x : ι → ℝ) : E (F x) = E s*(∏ i, E (x i)) := by
    unfold E F
    rw [mul_add,Finset.mul_sum,Real.exp_add,Real.exp_sum]
  change (∫ x, E (F x) ∂μ) = _
  simp_rw [he,integral_const_mul]
  rw [integral_fintype_prod_eq_prod]

end NHBandPoisson
