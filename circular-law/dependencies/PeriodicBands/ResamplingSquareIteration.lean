module

public import PeriodicBands.SquareResamplingAverages
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # A finite resampling process with centered increments has additive square cost -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem resampling_square_step {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Ω × Ξ → Ω} (hT : MeasurePreserving T (μ.prod ν) μ)
    {A B : Ω → ℝ} (hB : Measurable B) {v : ℝ}
    (hiA : Integrable (fun x => A x ^ 2) μ)
    (hStep : ∀ᵐ x ∂μ,
      Integrable (fun y => B (T (x, y)) - A x) ν ∧
      Integrable (fun y => (B (T (x, y)) - A x) ^ 2) ν ∧
      (∫ y, B (T (x, y)) - A x ∂ν) = 0 ∧
      (∫ y, (B (T (x, y)) - A x) ^ 2 ∂ν) ≤ v) :
    Integrable (fun x => B x ^ 2) μ ∧
      (∫ x, B x ^ 2 ∂μ) ≤ (∫ x, A x ^ 2 ∂μ) + v := by
  let J : Ω × Ξ → ℝ := fun p => B (T p) ^ 2
  have hJm : Measurable J := (hB.comp hT.measurable).pow_const 2
  have hFormula (x : Ω) : (fun y => J (x, y)) =
      (fun y => A x ^ 2 + 2 * A x * (B (T (x, y)) - A x) + (B (T (x, y)) - A x) ^ 2) := by
    funext y
    dsimp only [J]
    ring
  have hSections : ∀ᵐ x ∂μ, Integrable (fun y => J (x, y)) ν := by
    filter_upwards [hStep] with x hx
    rw [hFormula]
    exact ((integrable_const _).add (hx.1.const_mul (2 * A x))).add hx.2.1
  have hInner : ∀ᵐ x ∂μ, (∫ y, J (x, y) ∂ν) ≤ A x ^ 2 + v := by
    filter_upwards [hStep] with x hx
    have hLin : Integrable (fun y => A x ^ 2 + 2 * A x * (B (T (x, y)) - A x)) ν :=
      (integrable_const _).add (hx.1.const_mul (2 * A x))
    rw [hFormula, integral_add hLin hx.2.1,
      integral_add (integrable_const (A x ^ 2)) (hx.1.const_mul (2 * A x)), integral_const_mul, hx.2.2.1]
    simpa only [integral_const, probReal_univ, one_smul, mul_zero, add_zero] using
      add_le_add (le_refl (A x ^ 2)) hx.2.2.2
  have hNorm (x : Ω) : (∫ y, ‖J (x, y)‖ ∂ν) = ∫ y, J (x, y) ∂ν := by
    apply integral_congr_ae
    exact ae_of_all ν (fun y => Real.norm_of_nonneg (sq_nonneg _))
  have hInnerInt : Integrable (fun x => ∫ y, ‖J (x, y)‖ ∂ν) μ := by
    apply (hiA.add (integrable_const v)).mono_nonneg
      (hJm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all μ (fun x => integral_nonneg (fun y => norm_nonneg _)))
    simpa only [hNorm, Pi.add_apply] using hInner
  have hJi : Integrable J (μ.prod ν) :=
    (integrable_prod_iff hJm.aestronglyMeasurable).mpr ⟨hSections, hInnerInt⟩
  have hBi : Integrable (fun x => B x ^ 2) μ :=
    (hT.integrable_comp (hB.pow_const 2).aestronglyMeasurable).mp hJi
  refine ⟨hBi, ?_⟩
  have hEq : (∫ x, B x ^ 2 ∂μ) = ∫ p, J p ∂μ.prod ν :=
    (EllipticLaw.integral_comp_measurePreserving hT (hB.pow_const 2).aestronglyMeasurable).symm
  rw [hEq, integral_prod J hJi]
  have h := integral_mono_ae hJi.integral_prod_left (hiA.add (integrable_const v)) hInner
  change (∫ x, (∫ y, J (x, y) ∂ν) ∂μ) ≤ ∫ x, A x ^ 2 + v ∂μ at h
  rw [integral_add hiA (integrable_const v)] at h
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem resampling_square_iteration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
    {Ξ : Fin N → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (ν : (i : Fin N) → Measure (Ξ i)) [∀ i, IsProbabilityMeasure (ν i)]
    (T : (i : Fin N) → Ω × Ξ i → Ω)
    (hT : ∀ i, MeasurePreserving (T i) (μ.prod (ν i)) μ)
    (M : ℕ → Ω → ℝ) (hM : ∀ k, Measurable (M k)) (hZero : ∀ x, M 0 x = 0)
    (c : ℕ → ℝ)
    (hStep : ∀ i : Fin N, ∀ᵐ x ∂μ,
      Integrable (fun y => M (i + 1) (T i (x, y)) - M i x) (ν i) ∧
      Integrable (fun y => (M (i + 1) (T i (x, y)) - M i x) ^ 2) (ν i) ∧
      (∫ y, M (i + 1) (T i (x, y)) - M i x ∂ν i) = 0 ∧
      (∫ y, (M (i + 1) (T i (x, y)) - M i x) ^ 2 ∂ν i) ≤ c i.val) :
    Integrable (fun x => M N x ^ 2) μ ∧
      (∫ x, M N x ^ 2 ∂μ) ≤ ∑ k ∈ Finset.range N, c k := by
  have hBound : ∀ k : ℕ, k ≤ N → Integrable (fun x => M k x ^ 2) μ ∧
      (∫ x, M k x ^ 2 ∂μ) ≤ ∑ j ∈ Finset.range k, c j := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [hZero, zero_pow (by norm_num : 2 ≠ 0), Finset.range_zero, Finset.sum_empty, integral_zero]
      exact ⟨integrable_const _, le_rfl⟩
    | succ k ih =>
      intro hk
      let i : Fin N := ⟨k, by omega⟩
      have hPrev := ih (by omega)
      have hNext := resampling_square_step μ (ν i) (hT i) (hM (k + 1)) hPrev.1 (hStep i)
      refine ⟨hNext.1, ?_⟩
      rw [Finset.sum_range_succ]
      exact hNext.2.trans (add_le_add hPrev.2 le_rfl)
  exact hBound N le_rfl

end PeriodicBands
