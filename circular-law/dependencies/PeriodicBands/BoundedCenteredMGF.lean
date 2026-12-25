module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Explicit centered bounded-variable exponential bounds

Hoeffding's lemma is converted to a real-valued constant, then independent
coordinate products give a quadratic moment bound for their weighted sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem bounded_nonnegative_centered_mgf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : AEMeasurable f μ)
    {D : ℝ} (hD : 0 ≤ D) (hBound : ∀ᵐ x ∂μ, f x ∈ Set.Icc 0 D) (t : ℝ) :
    Integrable (fun x => Real.exp (t * (f x - ∫ y, f y ∂μ))) μ ∧
      (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ Real.exp (D ^ 2 * t ^ 2 / 8) := by
  have hSub := hasSubgaussianMGF_of_mem_Icc hf hBound
  refine ⟨hSub.integrable_exp_mul t, ?_⟩
  have h := hSub.mgf_le t
  change (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ _ at h
  convert h using 1
  congr 1
  simp only [sub_zero, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
    coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hD]
  ring

theorem independent_bounded_centered_mgf {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : (i : ι) → Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (f : (i : ι) → Ω i → ℝ)
    (hf : ∀ i, AEMeasurable (f i) (μ i)) (D : ι → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hBound : ∀ i, ∀ᵐ x ∂μ i, f i x ∈ Set.Icc 0 (D i)) (a : ι → ℝ) (t : ℝ) :
    Integrable (fun x : (i : ι) → Ω i => Real.exp (t * ∑ i, a i * (f i (x i) - ∫ y, f i y ∂μ i))) (Measure.pi μ) ∧
      (∫ x : (i : ι) → Ω i, Real.exp (t * ∑ i, a i * (f i (x i) - ∫ y, f i y ∂μ i)) ∂Measure.pi μ) ≤
        Real.exp ((t ^ 2 / 8) * ∑ i, D i ^ 2 * a i ^ 2) := by
  have hOne (i : ι) := bounded_nonnegative_centered_mgf (μ i) (f i) (hf i) (hD i) (hBound i) (t * a i)
  have hFactor (x : (i : ι) → Ω i) : Real.exp (t * ∑ i, a i * (f i (x i) - ∫ y, f i y ∂μ i)) =
      ∏ i, Real.exp ((t * a i) * (f i (x i) - ∫ y, f i y ∂μ i)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  have hInt : Integrable (fun x : (i : ι) → Ω i =>
      ∏ i, Real.exp ((t * a i) * (f i (x i) - ∫ y, f i y ∂μ i))) (Measure.pi μ) :=
    Integrable.fintype_prod_dep (fun i => (hOne i).1)
  refine ⟨by simpa only [hFactor] using hInt, ?_⟩
  simp only [hFactor]
  rw [integral_fintype_prod_eq_prod (fun i (x : Ω i) => Real.exp ((t * a i) * (f i x - ∫ y, f i y ∂μ i)))]
  calc
    _ ≤ ∏ i, Real.exp (D i ^ 2 * (t * a i) ^ 2 / 8) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact integral_nonneg (fun _ => (Real.exp_pos _).le)
      · intro i _
        exact (hOne i).2
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end PeriodicBands
