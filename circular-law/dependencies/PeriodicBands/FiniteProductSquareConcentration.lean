module

public import PeriodicBands.FutureAverageSquare
public import PeriodicBands.ResamplingSquareIteration
public import Mathlib.Probability.Moments.Variance

/-! # Independent-coordinate variance control from square resampling bounds -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

variable {N : ℕ} {E : Fin N → Type*} [∀ i, MeasurableSpace (E i)]

theorem finite_product_centered_square_of_resampling
    (μ : (i : Fin N) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : ((i : Fin N) → E i) → ℝ} (hF : Measurable F)
    (hFib : ∀ k x, Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi μ))
    (c : ℕ → ℝ) (hc : ∀ k < N, 0 ≤ c k)
    (hRes : ∀ (i : Fin N) (x : (j : Fin N) → E j),
      Integrable (fun p : E i × E i => (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2) ((μ i).prod (μ i)) ∧
      (∫ p : E i × E i, (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2 ∂(μ i).prod (μ i)) ≤ c i.val) :
    Integrable (fun x => (F x - ∫ y, F y ∂Measure.pi μ) ^ 2) (Measure.pi μ) ∧
      (∫ x, (F x - ∫ y, F y ∂Measure.pi μ) ^ 2 ∂Measure.pi μ) ≤ ∑ k ∈ Finset.range N, c k := by
  let m := ∫ y, F y ∂Measure.pi μ
  let M := fun k x => futureAverage μ F k x - m
  have hM (k : ℕ) : Measurable (M k) := (futureAverage_measurable μ hF k).sub measurable_const
  have hZero (x : (j : Fin N) → E j) : M 0 x = 0 := by
    simp only [M, futureAverage_zero, m, sub_self]
  have hStep : ∀ i : Fin N, ∀ᵐ x ∂Measure.pi μ,
      Integrable (fun z => M (i + 1) (Function.update x i z) - M i x) (μ i) ∧
      Integrable (fun z => (M (i + 1) (Function.update x i z) - M i x) ^ 2) (μ i) ∧
      (∫ z, M (i + 1) (Function.update x i z) - M i x ∂μ i) = 0 ∧
      (∫ z, (M (i + 1) (Function.update x i z) - M i x) ^ 2 ∂μ i) ≤ c i.val := by
    intro i
    apply ae_of_all
    intro x
    have h := futureAverage_centered_square_step μ hF c hc hRes i.val i.isLt x (hFib i.val x)
    have hEq (z : E i) : M (i + 1) (Function.update x i z) - M i x =
        futureAverage μ F (i + 1) (Function.update x i z) - futureAverage μ F i x := by dsimp only [M]; ring
    simpa only [hEq] using h
  have h := resampling_square_iteration (Measure.pi μ) N μ
    (fun i p => Function.update p.1 i p.2) (coordinateResampling_measurePreserving μ) M hM hZero c hStep
  have hLast : M N = (fun x => F x - ∫ y, F y ∂Measure.pi μ) := by
    funext x
    simp only [M, futureAverage_all, m]
  rwa [hLast] at h

theorem finite_product_variance_of_resampling
    (μ : (i : Fin N) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : ((i : Fin N) → E i) → ℝ} (hF : Measurable F)
    (hFib : ∀ k x, Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi μ))
    (c : ℕ → ℝ) (hc : ∀ k < N, 0 ≤ c k)
    (hRes : ∀ (i : Fin N) (x : (j : Fin N) → E j),
      Integrable (fun p : E i × E i => (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2) ((μ i).prod (μ i)) ∧
      (∫ p : E i × E i, (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2 ∂(μ i).prod (μ i)) ≤ c i.val) :
    variance F (Measure.pi μ) ≤ ∑ k ∈ Finset.range N, c k := by
  rw [variance_eq_integral hF.aemeasurable]
  exact (finite_product_centered_square_of_resampling μ hF hFib c hc hRes).2

end PeriodicBands
