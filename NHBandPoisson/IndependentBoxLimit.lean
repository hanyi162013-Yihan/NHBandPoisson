module

public import NHBandPoisson.IndependentBoxLaplace
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! The independent-array passage to a Poisson Laplace functional. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

/-- Rare independent boxes have a Poisson Laplace limit when their linearized
intensity converges and both the squared losses and multiple-hit counts vanish. -/
theorem independentBoxLaplace_tendsto {N : Type*} (l : Filter N)
    {I : N → Type*} [∀ n, Fintype (I n)]
    {X J : (n : N) → I n → Type*}
    [∀ n i, MeasurableSpace (X n i)] [∀ n i, Fintype (J n i)]
    (μ : (n : N) → (i : I n) → Measure (X n i)) [∀ n i, IsProbabilityMeasure (μ n i)]
    (a : (n : N) → (i : I n) → X n i → J n i → ℝ)
    (ha : ∀ n i, Measurable (a n i)) (ha₀ : ∀ n i x j, 0 ≤ a n i x j)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hq : Tendsto (fun n ↦ ∑ i, expectedBoxLoss (μ n) (a n) i ^ 2) l (𝓝 0))
    (he : Tendsto (fun n ↦ ∑ i, expectedBoxMultipleHit (μ n) (a n) i) l (𝓝 0))
    (hm : Tendsto (fun n ↦ ∑ i, expectedBoxLinearized (μ n) (a n) i) l (𝓝 Λ)) :
    Tendsto (fun n ↦ ∫ x, Real.exp (-(∑ i, ∑ j, a n i (x i) j)) ∂Measure.pi (μ n))
      l (𝓝 (Real.exp (-Λ))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh : Tendsto (fun n ↦ |(∑ i, expectedBoxLinearized (μ n) (a n) i) - Λ|) l (𝓝 0) := by
    simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hm
  have hE := (hq.add he).add hh
  simp only [zero_add] at hE
  apply squeeze_zero (fun _ ↦ dist_nonneg) _ hE
  intro n
  rw [Real.dist_eq]
  exact independentBoxLaplace_error (μ n) (a n) (ha n) (ha₀ n) hΛ

/-- A uniform one-box loss bound tending to zero controls the sum of squared
losses when the total linearized intensity has a finite limit. -/
theorem tendsto_sum_sq_of_tendsto_boxLinearized {N : Type*} (l : Filter N)
    {I : N → Type*} [∀ n, Fintype (I n)]
    (p m : (n : N) → I n → ℝ) (b : N → ℝ)
    (hp : ∀ n i, 0 ≤ p n i) (hpm : ∀ n i, p n i ≤ m n i)
    (hpb : ∀ n i, p n i ≤ b n) (hb₀ : ∀ n, 0 ≤ b n)
    (hb : Tendsto b l (𝓝 0)) {Λ : ℝ}
    (hm : Tendsto (fun n ↦ ∑ i, m n i) l (𝓝 Λ)) :
    Tendsto (fun n ↦ ∑ i, p n i ^ 2) l (𝓝 0) := by
  have hUpper : Tendsto (fun n ↦ b n * ∑ i, m n i) l (𝓝 0) := by
    simpa only [zero_mul] using hb.mul hm
  apply squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _ hUpper
  intro n
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_right (hpb n i) (hp n i)).trans
    (mul_le_mul_of_nonneg_left (hpm n i) (hb₀ n))

end NHBandPoisson
