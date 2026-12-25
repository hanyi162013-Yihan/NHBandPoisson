module

public import NHBandPoisson.GaussianFourthMoment
public import Mathlib.MeasureTheory.Constructions.Pi

/-! A fourth-moment union bound controls the maximum of a finite
standard Gaussian vector after division by the square root of its size. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace NHBandPoisson

theorem measureReal_standardGaussianProduct_norm_gt_le (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    (Measure.pi (fun _ : Fin ℓ ↦ gaussianReal 0 1)).real {x : Fin ℓ → ℝ | r < ‖x‖} ≤
      3 * (ℓ : ℝ) / r ^ 4 := by
  let ν := Measure.pi (fun _ : Fin ℓ ↦ gaussianReal 0 1)
  let A (i : Fin ℓ) := {x : Fin ℓ → ℝ | r < |x i|}
  have hA : {x : Fin ℓ → ℝ | r < ‖x‖} ⊆ ⋃ i, A i := by
    intro x hx
    by_contra h
    have hNorm : ‖x‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
      rw [Real.norm_eq_abs]
      exact le_of_not_gt fun hi ↦ h (mem_iUnion.mpr ⟨i, hi⟩)
    exact (show r < ‖x‖ from hx).not_ge hNorm
  have hI : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
    have hG : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.hasGaussianLaw_id
    exact integrable_four_of_hasGaussianLaw hG
  have hM : (gaussianReal 0 1).real {x : ℝ | r < |x|} ≤ 3 / r ^ 4 := by
    have hMark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all (gaussianReal 0 1) (fun x : ℝ ↦ pow_nonneg (sq_nonneg x) 2 : ∀ x : ℝ, 0 ≤ (x ^ 2) ^ 2))
      (show Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (gaussianReal 0 1) by simpa only [← pow_mul] using hI)
      (r ^ 4)
    have hSub : {x : ℝ | r < |x|} ⊆ {x : ℝ | r ^ 4 ≤ (x ^ 2) ^ 2} := by
      intro x hx
      have h := pow_le_pow_left₀ hr.le (show r < |x| from hx).le 4
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul |x|, sq_abs] at h
      exact h
    apply (le_div_iff₀ (pow_pos hr 4)).mpr
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (pow_nonneg hr.le _)).trans
      (hMark.trans_eq ?_)
    rw [show (fun x : ℝ ↦ (x ^ 2) ^ 2) = (fun x ↦ x ^ 4) by funext x; ring,
      integral_four_gaussianReal_zero]
    norm_num
  have hAE (i : Fin ℓ) : ν.real (A i) ≤ 3 / r ^ 4 := by
    have h := measurePreserving_eval (fun _ : Fin ℓ ↦ gaussianReal 0 1) i
    change ν.real ((fun x : Fin ℓ → ℝ ↦ x i) ⁻¹' {x : ℝ | r < |x|}) ≤ _
    rw [h.measureReal_preimage
      ((isOpen_lt continuous_const continuous_abs).measurableSet.nullMeasurableSet)]
    exact hM
  calc
    _ ≤ ∑ i, ν.real (A i) := (measureReal_mono hA).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _ : Fin ℓ, 3 / r ^ 4 := Finset.sum_le_sum fun i _ ↦ hAE i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end NHBandPoisson
