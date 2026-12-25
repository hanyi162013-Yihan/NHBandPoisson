module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Monoid

/-! Mean-norm convergence under a varying finite reference law
is stable under finite linear combinations. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {E : Type*} [NormedAddCommGroup E]

theorem tendsto_integral_norm_finsetSum_sub_const {I : Type*}
    (S : Finset I) (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (f : I → (n : ℕ) → Ω n → E) (g : I → E)
    (hI : ∀ i∈S, ∀ n, Integrable (f i n) (μ n))
    (hF : ∀ i∈S, Tendsto (fun n ↦ ∫ x, ‖f i n x-g i‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖(∑ i ∈ S, f i n x)-(∑ i ∈ S, g i)‖ ∂μ n) atTop (𝓝 0) := by
  have h := tendsto_finsetSum S (fun i hi ↦ hF i hi)
  simp only [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)
  · filter_upwards with n
    have hD (i) (hi : i∈S) : Integrable (fun x ↦ ‖f i n x-g i‖) (μ n) :=
      ((hI i hi n).sub (integrable_const _)).norm
    rw [← integral_finsetSum S hD]
    have hU : Integrable (fun x ↦ ∑ i ∈ S, f i n x) (μ n) :=
      integrable_finsetSum S (fun i hi ↦ hI i hi n)
    refine integral_mono (hU.sub (integrable_const _)).norm (integrable_finsetSum S hD) fun x ↦ ?_
    simp only [← Finset.sum_sub_distrib]
    exact norm_sum_le _ _

end NHBandPoisson
