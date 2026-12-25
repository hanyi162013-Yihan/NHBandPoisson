module

public import PeriodicBands.OriginalNoisePolynomialCutoff

/-! # An arbitrary original-noise norm threshold is controlled by row second moments -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem original_noise_operator_norm_tail_from_row_variance {m w : ℕ}
    (laws : Fin m → Fin w → RealEntryLaw) (θ : Fin m → Fin w → ℝ)
    {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T) (hRow : ∀ i, (∑ j, θ i j ^ 2 / w) ≤ B) :
    (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real
      {x | T < ‖originalRectangularNoise θ x‖} ≤ (m : ℝ) * B / T ^ 2 := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let E := fun x : Fin m → Fin w → ℝ => ∑ i, ∑ j, ‖originalRectangularNoise θ x i j‖ ^ 2
  have hInt : Integrable E μ := integrable_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => original_noise_entry_square_integrable laws θ i j))
  have hNonneg (x : Fin m → Fin w → ℝ) : 0 ≤ E x :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hMean : (∫ x, E x ∂μ) ≤ (m : ℝ) * B := by
    rw [original_noise_energy_expectation]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hRow i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hNonneg) hInt (T ^ 2)
  have hSub : {x | T < ‖originalRectangularNoise θ x‖} ⊆ {x | T ^ 2 ≤ E x} := by
    intro x hx
    have hOp := rectangular_l2_operator_le_sqrt_energy (originalRectangularNoise θ x)
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hOp 2
    rw [Real.sq_sqrt (hNonneg x)] at hSq
    have hStrict := pow_lt_pow_left₀ hx hT.le (by norm_num : (2 : ℕ) ≠ 0)
    exact hStrict.le.trans hSq
  have hBound := (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (sq_nonneg T)).trans (hMark.trans hMean)
  apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
  simpa only [mul_comm] using hBound

end PeriodicBands
