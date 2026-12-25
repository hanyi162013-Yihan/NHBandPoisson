module

public import PeriodicBands.ComplexNoiseGraphMoment

/-! # The original finite-variance noise has a linear graph-volume bound with exponential failure -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem complex_noise_graph_volume_exponential_tail {m w : ℕ}
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hRow : ∀ i, (∑ j, ‖θ i j‖ ^ 2 / w) ≤ B) :
    (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real
      {x | (m : ℝ) * (1 + Real.log (1 + B)) / 2 <
        rectangularGraphLogVolume (complexRectangularNoise θ x)} ≤ Real.exp (-(m : ℝ)) := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let V := fun x => rectangularGraphLogVolume (complexRectangularNoise θ x)
  let E := fun x => Real.exp (2 * V x)
  let threshold := Real.exp ((m : ℝ) * (1 + Real.log (1 + B)))
  have hMoment := complex_noise_graph_exponential_moment_row_budget laws θ hB hRow
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun x => (Real.exp_pos (2 * V x)).le))
    hMoment.1 threshold
  have hSub : {x | (m : ℝ) * (1 + Real.log (1 + B)) / 2 < V x} ⊆ {x | threshold ≤ E x} := by
    intro x hx
    change Real.exp ((m : ℝ) * (1 + Real.log (1 + B))) ≤ Real.exp (2 * V x)
    apply Real.exp_le_exp.mpr
    change (m : ℝ) * (1 + Real.log (1 + B)) / 2 < V x at hx
    linarith
  have hBound : threshold * μ.real {x | (m : ℝ) * (1 + Real.log (1 + B)) / 2 < V x} ≤ (1 + B) ^ m :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (Real.exp_pos _).le).trans (hMark.trans hMoment.2)
  have hThreshold : threshold * Real.exp (-(m : ℝ)) = (1 + B) ^ m := by
    dsimp only [threshold]
    rw [← Real.exp_add, show (m : ℝ) * (1 + Real.log (1 + B)) + -(m : ℝ) =
      (m : ℝ) * Real.log (1 + B) by ring, Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 1 + B)]
  change μ.real {x | (m : ℝ) * (1 + Real.log (1 + B)) / 2 < V x} ≤ Real.exp (-(m : ℝ))
  exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp (hBound.trans_eq hThreshold.symm)

end PeriodicBands
