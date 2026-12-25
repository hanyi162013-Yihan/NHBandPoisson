module

public import NHBandPoisson.SphericalMaximumGumbel
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Coordinate error bounds outside a vanishing event transfer the
joint weak limit of a finite-dimensional mark and unchanged geometry. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {I X : Type*} [Fintype I]
variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem tendsto_jointObservation_of_coordinateErrorEnvelope
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {R : ∀ n, Ω n → X} (hR : ∀ n, Measurable (R n))
    {F G : ∀ n, Ω n → EuclideanSpace ℝ I} (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    {Q : ProbabilityMeasure (X × EuclideanSpace ℝ I)}
    (hWeak : Tendsto (fun n ↦ observationLaw (μ n) ((hR n).prodMk (hF n))) atTop (𝓝 Q))
    (E : ∀ n, Set (Ω n)) (hE : Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 0))
    (a : ℕ → I → ℝ) (ha : ∀ i, Tendsto (fun n ↦ a n i) atTop (𝓝 0))
    (hBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, x ∉ E n → ∀ i, |F n x i - G n x i| ≤ a n i) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hR n).prodMk (hG n))) atTop (𝓝 Q) := by
  let A n (x : Ω n) := (R n x, F n x)
  let B n (x : Ω n) := (R n x, G n x)
  have hA n : Measurable (A n) := (hR n).prodMk (hF n)
  have hB n : Measurable (B n) := (hR n).prodMk (hG n)
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hA hB hWeak
  intro ε hε
  let S n := ∑ i, (a n i) ^ 2
  have hS : Tendsto S atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ ↦ (ha i).pow 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hE
  filter_upwards [hBound, hS.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn hSₙ
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hn] with x hx hFar
  by_contra hOut
  have hSq : dist (A n x) (B n x) ^ 2 ≤ S n := by
    rw [Prod.dist_eq, show dist (A n x).1 (B n x).1 = 0 from dist_self _, max_eq_right dist_nonneg,
      dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    unfold S
    apply Finset.sum_le_sum
    intro i _
    change (F n x i - G n x i) ^ 2 ≤ a n i ^ 2
    have h := pow_le_pow_left₀ (abs_nonneg _) (hx hOut i) 2
    simpa only [sq_abs] using h
  have hNear : dist (A n x) (B n x) ≤ ε :=
    (sq_le_sq₀ dist_nonneg hε.le).mp (hSq.trans hSₙ.le)
  exact (not_lt_of_ge hNear) hFar

end NHBandPoisson
