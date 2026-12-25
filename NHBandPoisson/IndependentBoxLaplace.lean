module

public import NHBandPoisson.PoissonCell
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Order.OrderClosed

/-! A finite-array Laplace estimate and its Poisson convergence consequence. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

private theorem integrable_nonneg_le_const {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) {C : ℝ} (h₀ : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (h₀ x)]
    exact hC x)

variable {I : Type*} [Fintype I] {X J : I → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, Fintype (J i)]

noncomputable def expectedBoxLoss (μ : (i : I) → Measure (X i))
    (a : (i : I) → X i → J i → ℝ) (i : I) : ℝ :=
  ∫ x, poissonCellLoss (a i x) ∂μ i

noncomputable def expectedBoxLinearized (μ : (i : I) → Measure (X i))
    (a : (i : I) → X i → J i → ℝ) (i : I) : ℝ :=
  ∫ x, poissonCellLinearized (a i x) ∂μ i

noncomputable def expectedBoxMultipleHit (μ : (i : I) → Measure (X i))
    (a : (i : I) → X i → J i → ℝ) (i : I) : ℝ :=
  ∫ x, poissonCellMultipleHit (a i x) ∂μ i

/-- Quantitative error in the Laplace functional of a finite independent array,
allowing each box its own probability space and number of sites. -/
theorem independentBoxLaplace_error (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (a : (i : I) → X i → J i → ℝ) (ha : ∀ i, Measurable (a i)) (ha₀ : ∀ i x j, 0 ≤ a i x j)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    |(∫ x, Real.exp (-(∑ i, ∑ j, a i (x i) j)) ∂Measure.pi μ) - Real.exp (-Λ)| ≤
      (∑ i, expectedBoxLoss μ a i ^ 2) +
        (∑ i, expectedBoxMultipleHit μ a i) + |(∑ i, expectedBoxLinearized μ a i) - Λ| := by
  let p := expectedBoxLoss μ a
  let m := expectedBoxLinearized μ a
  let e := expectedBoxMultipleHit μ a
  let G (i : I) (x : X i) := Real.exp (-(∑ j, a i x j))
  have hGm (i : I) : Measurable (G i) :=
    (Real.continuous_exp.measurable.comp
      ((Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).comp (ha i)).neg))
  have hGi (i : I) : Integrable (G i) (μ i) :=
    integrable_nonneg_le_const (hGm i) (fun _ ↦ Real.exp_nonneg _) (fun x ↦
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ ha₀ i x j)))
  have hPi (i : I) : Integrable (fun x ↦ poissonCellLoss (a i x)) (μ i) :=
    integrable_nonneg_le_const ((measurable_poissonCellLoss _).comp (ha i))
      (fun x ↦ poissonCellLoss_nonneg (ha₀ i x)) (fun _ ↦ poissonCellLoss_le_one _)
  have hMi (i : I) : Integrable (fun x ↦ poissonCellLinearized (a i x)) (μ i) :=
    integrable_nonneg_le_const ((measurable_poissonCellLinearized _).comp (ha i))
      (fun x ↦ (poissonCellLoss_nonneg (ha₀ i x)).trans (poissonCellLoss_le_linearized (ha₀ i x)))
      (fun x ↦ (poissonCellLinearized_le_hitCount (a i x)).trans (poissonCellHitCount_le_card _))
  have hEi (i : I) : Integrable (fun x ↦ poissonCellMultipleHit (a i x)) (μ i) := by
    apply integrable_nonneg_le_const ((measurable_poissonCellMultipleHit _).comp (ha i)) (C := (Fintype.card (J i) : ℝ))
    · intro x
      unfold poissonCellMultipleHit
      exact ite_nonneg (poissonCellHitCount_nonneg _) le_rfl
    · intro x
      change (if 2 ≤ poissonCellHitCount (a i x) then poissonCellHitCount (a i x) else 0) ≤ _
      split_ifs
      · exact poissonCellHitCount_le_card _
      · positivity
  have hp₀ (i : I) : 0 ≤ p i := integral_nonneg fun x ↦ poissonCellLoss_nonneg (ha₀ i x)
  have hp₁ (i : I) : p i ≤ 1 := by
    have h := integral_mono (hPi i) (integrable_const (1 : ℝ)) (fun x ↦ poissonCellLoss_le_one (a i x))
    simpa [p, expectedBoxLoss] using h
  have hpm (i : I) : p i ≤ m i :=
    integral_mono (hPi i) (hMi i) (fun x ↦ poissonCellLoss_le_linearized (ha₀ i x))
  have hme (i : I) : m i - p i ≤ e i := by
    change (∫ x, poissonCellLinearized (a i x) ∂μ i) - (∫ x, poissonCellLoss (a i x) ∂μ i) ≤ _
    rw [← integral_sub (hMi i) (hPi i)]
    exact integral_mono ((hMi i).sub (hPi i)) (hEi i)
      (fun x ↦ poissonCellLinearized_sub_loss_le_multipleHit (ha₀ i x))
  have hFac : (∫ x, Real.exp (-(∑ i, ∑ j, a i (x i) j)) ∂Measure.pi μ) = ∏ i, (1 - p i) := by
    have hPoint (x : (i : I) → X i) : Real.exp (-(∑ i, ∑ j, a i (x i) j)) = ∏ i, G i (x i) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
    simp_rw [hPoint, integral_fintype_prod_eq_prod]
    apply Finset.prod_congr rfl
    intro i _
    have h : p i = 1 - ∫ x, G i x ∂μ i := by
      change (∫ x, 1 - G i x ∂μ i) = _
      rw [integral_sub (integrable_const _) (hGi i)]
      simp
    rw [h, sub_sub_cancel]
  have hErr : |(∑ i, p i) - Λ| ≤ (∑ i, e i) + |(∑ i, m i) - Λ| := by
    have hS : (∑ i, p i) ≤ ∑ i, m i := Finset.sum_le_sum fun i _ ↦ hpm i
    calc
      _ ≤ |(∑ i, p i) - (∑ i, m i)| + |(∑ i, m i) - Λ| := by
        rw [show (∑ i, p i) - Λ = ((∑ i, p i) - (∑ i, m i)) + ((∑ i, m i) - Λ) by ring]
        exact abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hS), neg_sub, ← Finset.sum_sub_distrib]
        exact add_le_add_left (Finset.sum_le_sum fun i _ ↦ hme i) _
  rw [hFac]
  exact (poisson_survival_product_error Finset.univ p hp₀ hp₁ hΛ).trans (by
    rw [add_assoc]
    exact add_le_add_right hErr _)

end NHBandPoisson
