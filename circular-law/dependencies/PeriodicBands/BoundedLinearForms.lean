module

public import PeriodicBands.BoundedCenteredMGF

/-! # Uniform sub-Gaussian linear forms in independent centered bounded coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem bounded_centered_linear_form_mgf {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0) (a : ι → ℝ) (t : ℝ) :
    Integrable (fun x : ι → ℝ => Real.exp (t * ∑ i, a i * x i)) (Measure.pi μ) ∧
      (∫ x : ι → ℝ, Real.exp (t * ∑ i, a i * x i) ∂Measure.pi μ) ≤
        Real.exp ((M ^ 2 * t ^ 2 / 2) * ∑ i, a i ^ 2) := by
  have hInt (i : ι) : Integrable (fun x : ℝ => x) (μ i) := by
    apply (MemLp.of_bound (p := (1 : ENNReal)) (by fun_prop) M ?_).integrable (by norm_num)
    simpa only [Real.norm_eq_abs] using hBound i
  have hShift (i : ι) : (∫ x : ℝ, x + M ∂μ i) = M := by
    rw [integral_add (hInt i) (integrable_const _), hMean i]
    simp
  have hBox (i : ι) : ∀ᵐ x ∂μ i, x + M ∈ Set.Icc 0 (2 * M) := by
    filter_upwards [hBound i] with x hx
    have hs := abs_le.mp hx
    constructor <;> linarith [hs.1, hs.2]
  have h := independent_bounded_centered_mgf μ (fun _ x => x + M) (fun _ => by fun_prop)
    (fun _ => 2 * M) (fun _ => by positivity) hBox a t
  refine ⟨by simpa only [hShift, add_sub_cancel_right] using h.1, ?_⟩
  have hb := h.2
  simp only [hShift, add_sub_cancel_right] at hb
  convert hb using 1
  rw [← Finset.mul_sum]
  congr 1
  ring

end PeriodicBands
