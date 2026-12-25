module

public import PeriodicBands.CoarseBlockOutsideData
public import PeriodicBands.RectangularOperatorEnergy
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

def coarseOutsideEnergy (w : ℕ) : (r : ℕ) → CoarseBlockOutsideData w r → ℝ
  | 0, _ => 0
  | r + 1, x => coarseOutsideEnergy w r x.1 +
      (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) + (∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2) +
      (∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2)

theorem coarseOutsideEnergy_measurable (w r : ℕ) : Measurable (coarseOutsideEnergy w r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      have hPrev : Measurable (fun x : CoarseBlockOutsideData w (r + 1) => coarseOutsideEnergy w r x.1) :=
        ih.comp measurable_fst
      change Measurable (fun x : CoarseBlockOutsideData w (r + 1) => coarseOutsideEnergy w r x.1 +
        (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) + (∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2) +
          (∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2))
      fun_prop

theorem coarseOutsideEnergy_nonneg (w r : ℕ) (x : CoarseBlockOutsideData w r) :
    0 ≤ coarseOutsideEnergy w r x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      dsimp only [coarseOutsideEnergy]
      exact add_nonneg (add_nonneg (add_nonneg (ih x.1)
        (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))))
          (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))))
            (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))

theorem matrix_operator_square_le_entry_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg A) (rectangular_l2_operator_le_sqrt_energy A) 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))] at h

theorem coarseOutsideNorm_square_le_energy (w r : ℕ) (x : CoarseBlockOutsideData w r) :
    coarseOutsideNorm w r x ^ 2 ≤ coarseOutsideEnergy w r x := by
  induction r with
  | zero => simp only [coarseOutsideNorm, coarseOutsideEnergy, zero_pow (by omega : (2 : ℕ) ≠ 0), le_refl]
  | succ r ih =>
      have hPrev := ih x.1
      have hB := matrix_operator_square_le_entry_energy x.2.1
      have hC := matrix_operator_square_le_entry_energy x.2.2.1
      have hD := matrix_operator_square_le_entry_energy x.2.2.2
      have hPrev0 := coarseOutsideEnergy_nonneg w r x.1
      have hB0 : 0 ≤ ∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2 := by positivity
      have hC0 : 0 ≤ ∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2 := by positivity
      have hD0 : 0 ≤ ∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2 := by positivity
      dsimp only [coarseOutsideNorm, coarseOutsideEnergy]
      rcases le_total (coarseOutsideNorm w r x.1) (max ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖)) with h | h
      · rw [max_eq_right h]
        rcases le_total ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖) with h | h
        · rw [max_eq_right h]
          rcases le_total ‖x.2.2.1‖ ‖x.2.2.2‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        · rw [max_eq_left h]; linarith
      · rw [max_eq_left h]; linarith

theorem coarseOutsideEnergy_components (w r : ℕ) (x : CoarseBlockOutsideData w (r + 1)) :
    coarseOutsideEnergy w r x.1 ≤ coarseOutsideEnergy w (r + 1) x ∧
      (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) ≤ coarseOutsideEnergy w (r + 1) x ∧
      (∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2) ≤ coarseOutsideEnergy w (r + 1) x ∧
      (∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2) ≤ coarseOutsideEnergy w (r + 1) x := by
  have hPrev := coarseOutsideEnergy_nonneg w r x.1
  have hB : 0 ≤ ∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2 := by positivity
  have hC : 0 ≤ ∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2 := by positivity
  have hD : 0 ≤ ∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2 := by positivity
  dsimp only [coarseOutsideEnergy]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem coarse_outside_norm_cap_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {w r : ℕ} (hw : 0 < w)
    (off : Ω → CoarseBlockOutsideData w r)
    (hInt : Integrable (fun ω => coarseOutsideEnergy w r (off ω)) μ)
    {B : ℝ} (hMean : (∫ ω, coarseOutsideEnergy w r (off ω) ∂μ) ≤ B * w) :
    μ.real {ω | (w : ℝ) ^ 2 < coarseOutsideNorm w r (off ω)} ≤ B / (w : ℝ) ^ 3 := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun ω => coarseOutsideEnergy_nonneg w r (off ω)))
    hInt ((w : ℝ) ^ 4)
  have hSub : {ω | (w : ℝ) ^ 2 < coarseOutsideNorm w r (off ω)} ⊆
      {ω | (w : ℝ) ^ 4 ≤ coarseOutsideEnergy w r (off ω)} := by
    intro ω hω
    change (w : ℝ) ^ 2 < coarseOutsideNorm w r (off ω) at hω
    change (w : ℝ) ^ 4 ≤ coarseOutsideEnergy w r (off ω)
    have hSq := pow_lt_pow_left₀ hω (sq_nonneg (w : ℝ)) (by omega : (2 : ℕ) ≠ 0)
    have hEnergy := coarseOutsideNorm_square_le_energy w r (off ω)
    nlinarith
  apply (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub).trans
  apply (le_div_iff₀ (pow_pos hwR 3)).mpr
  have h := hMark.trans hMean
  exact (mul_le_mul_iff_of_pos_right hwR).mp (by nlinarith [h])

end PeriodicBands
