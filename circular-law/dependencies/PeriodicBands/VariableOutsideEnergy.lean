module

public import PeriodicBands.VariableBlockOutsideData
public import PeriodicBands.CoarseOutsideEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # One Hilbert--Schmidt budget controls every exposed coarse block -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def variableOutsideEnergy (v : ℕ → ℕ) : (r : ℕ) → VariableBlockOutsideData v r → ℝ
  | 0, _ => 0
  | r + 1, x => variableOutsideEnergy v r x.1 +
      (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) + (∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2) +
      (∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2)

theorem variableOutsideEnergy_measurable (v : ℕ → ℕ) (r : ℕ) : Measurable (variableOutsideEnergy v r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      have hPrev : Measurable (fun x : VariableBlockOutsideData v (r + 1) => variableOutsideEnergy v r x.1) :=
        ih.comp measurable_fst
      change Measurable (fun x : VariableBlockOutsideData v (r + 1) => variableOutsideEnergy v r x.1 +
        (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) + (∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2) +
          (∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2))
      fun_prop

theorem variableOutsideEnergy_nonneg (v : ℕ → ℕ) (r : ℕ) (x : VariableBlockOutsideData v r) :
    0 ≤ variableOutsideEnergy v r x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      dsimp only [variableOutsideEnergy]
      exact add_nonneg (add_nonneg (add_nonneg (ih x.1)
        (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))))
          (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))))
            (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))

theorem variableOutsideNorm_square_le_energy (v : ℕ → ℕ) (r : ℕ) (x : VariableBlockOutsideData v r) :
    variableOutsideNorm v r x ^ 2 ≤ variableOutsideEnergy v r x := by
  induction r with
  | zero => simp only [variableOutsideNorm, variableOutsideEnergy, zero_pow (by omega : (2 : ℕ) ≠ 0), le_refl]
  | succ r ih =>
      have hPrev := ih x.1
      have hB := matrix_operator_square_le_entry_energy x.2.1
      have hC := matrix_operator_square_le_entry_energy x.2.2.1
      have hD := matrix_operator_square_le_entry_energy x.2.2.2
      have hPrev0 := variableOutsideEnergy_nonneg v r x.1
      have hB0 : 0 ≤ ∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2 := by positivity
      have hC0 : 0 ≤ ∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2 := by positivity
      have hD0 : 0 ≤ ∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2 := by positivity
      dsimp only [variableOutsideNorm, variableOutsideEnergy]
      rcases le_total (variableOutsideNorm v r x.1) (max ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖)) with h | h
      · rw [max_eq_right h]
        rcases le_total ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖) with h | h
        · rw [max_eq_right h]
          rcases le_total ‖x.2.2.1‖ ‖x.2.2.2‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        · rw [max_eq_left h]; linarith
      · rw [max_eq_left h]; linarith

theorem variableOutsideEnergy_components (v : ℕ → ℕ) (r : ℕ) (x : VariableBlockOutsideData v (r + 1)) :
    variableOutsideEnergy v r x.1 ≤ variableOutsideEnergy v (r + 1) x ∧
      (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) ≤ variableOutsideEnergy v (r + 1) x ∧
      (∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2) ≤ variableOutsideEnergy v (r + 1) x ∧
      (∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2) ≤ variableOutsideEnergy v (r + 1) x := by
  have hPrev := variableOutsideEnergy_nonneg v r x.1
  have hB : 0 ≤ ∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2 := by positivity
  have hC : 0 ≤ ∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2 := by positivity
  have hD : 0 ≤ ∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2 := by positivity
  dsimp only [variableOutsideEnergy]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem variable_outside_norm_cap_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {v : ℕ → ℕ} {r M : ℕ} (hM : 0 < M)
    (off : Ω → VariableBlockOutsideData v r)
    (hInt : Integrable (fun ω => variableOutsideEnergy v r (off ω)) μ)
    {B : ℝ} (hMean : (∫ ω, variableOutsideEnergy v r (off ω) ∂μ) ≤ B * M) :
    μ.real {ω | (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω)} ≤ B / (M : ℝ) ^ 3 := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun ω => variableOutsideEnergy_nonneg v r (off ω)))
    hInt ((M : ℝ) ^ 4)
  have hSub : {ω | (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω)} ⊆
      {ω | (M : ℝ) ^ 4 ≤ variableOutsideEnergy v r (off ω)} := by
    intro ω hω
    change (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω) at hω
    change (M : ℝ) ^ 4 ≤ variableOutsideEnergy v r (off ω)
    have hSq := pow_lt_pow_left₀ hω (sq_nonneg (M : ℝ)) (by omega : (2 : ℕ) ≠ 0)
    have hEnergy := variableOutsideNorm_square_le_energy v r (off ω)
    nlinarith
  apply (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub).trans
  apply (le_div_iff₀ (pow_pos hMR 3)).mpr
  have h := hMark.trans hMean
  exact (mul_le_mul_iff_of_pos_right hMR).mp (by nlinarith [h])

end PeriodicBands
