module

public import EllipticLaw.Appendix.FiniteMeasureCauchySchwarz
public import PeriodicBands.NegativeLogCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Squared logarithmic moments pay for a failed spectral event

The measure may be probability times planar area. Its mass need not be one.
The bound uses the global L2 moment only on the failed event and the stronger
empirical squared-log budget on the successful event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem integrable_nonneg_of_integrable_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : Integrable (fun x => f x ^ 2) μ) : Integrable f μ := by
  apply ((integrable_const (1 : ℝ)).add hf2).mono_nonneg hf (ae_of_all μ hf0)
  exact ae_of_all μ (fun x => by
    change f x ≤ 1 + f x ^ 2
    nlinarith [sq_nonneg (f x - 1)])

theorem integral_failed_event_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : Integrable (fun x => f x ^ 2) μ)
    {E : Set Ω} (hE : MeasurableSet E) {p Q : ℝ} (hp : μ.real E ≤ p)
    (hQ : (∫ x, f x ^ 2 ∂μ) ≤ Q) :
    (∫ x, E.indicator f x ∂μ) ≤ Real.sqrt (p * Q) := by
  have hCS := EllipticLaw.integral_square_le_mass_mul_square_integral
    (μ.restrict E) hf.restrict hf2.restrict
  have hMass : (μ.restrict E).real Set.univ = μ.real E := by
    simp only [measureReal_def, Measure.restrict_apply_univ]
  rw [hMass] at hCS
  have hSquare : (∫ x in E, f x ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ :=
    setIntegral_le_integral hf2 (ae_of_all μ (fun x => sq_nonneg _))
  have hQ0 : 0 ≤ Q := (integral_nonneg (fun x => sq_nonneg (f x))).trans hQ
  have hp0 : 0 ≤ p := measureReal_nonneg.trans hp
  have hProduct : μ.real E * (∫ x in E, f x ^ 2 ∂μ) ≤ p * Q :=
    mul_le_mul hp (hSquare.trans hQ) (integral_nonneg (fun x => sq_nonneg _)) hp0
  rw [integral_indicator hE]
  apply (Real.le_sqrt (integral_nonneg hf0) (mul_nonneg hp0 hQ0)).mpr
  exact hCS.trans hProduct

theorem log_cutoff_integral_failure_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f t H : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (ht : AEStronglyMeasurable t μ)
    (hf0 : ∀ x, 0 ≤ f x) (ht0 : ∀ x, 0 ≤ t x) (htf : ∀ x, t x ≤ f x)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hH2 : Integrable (fun x => H x ^ 2) μ)
    {E : Set Ω} (hE : MeasurableSet E) {p Q A B T : ℝ}
    (hp : μ.real E ≤ p) (hQ : (∫ x, f x ^ 2 ∂μ) ≤ Q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 < T)
    (hGood : ∀ x ∉ E, T * t x ≤ A + B * H x ^ 2) :
    (∫ x, t x ∂μ) ≤ Real.sqrt (p * Q) +
      (A * μ.real Set.univ + B * (∫ x, H x ^ 2 ∂μ)) / T := by
  have hfi := integrable_nonneg_of_integrable_square μ hf hf0 hf2
  have hti : Integrable t μ := hfi.mono_nonneg ht (ae_of_all μ ht0) (ae_of_all μ htf)
  have hEi : Integrable (E.indicator f) μ := hfi.indicator hE
  have hBudget : Integrable (fun x => (A + B * H x ^ 2) / T) μ :=
    ((integrable_const A).add (hH2.const_mul B)).div_const T
  have hPoint (x : Ω) : t x ≤ E.indicator f x + (A + B * H x ^ 2) / T := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact (htf x).trans (le_add_of_nonneg_right (div_nonneg (by positivity) hT.le))
    · rw [Set.indicator_of_notMem hx, zero_add]
      apply (le_div_iff₀ hT).mpr
      simpa only [mul_comm] using hGood x hx
  have hInt := integral_mono hti (hEi.add hBudget) hPoint
  change (∫ x, t x ∂μ) ≤ ∫ x, E.indicator f x + (A + B * H x ^ 2) / T ∂μ at hInt
  rw [integral_add hEi hBudget, integral_div,
    integral_add (integrable_const A) (hH2.const_mul B), integral_const_mul,
    integral_const, smul_eq_mul] at hInt
  have hBad := integral_failed_event_le_sqrt μ hfi hf0 hf2 hE hp hQ
  calc
    _ ≤ (∫ x, E.indicator f x ∂μ) +
        (A * μ.real Set.univ + B * (∫ x, H x ^ 2 ∂μ)) / T := by simpa only [mul_comm] using hInt
    _ ≤ _ := add_le_add hBad le_rfl

end PeriodicBands
