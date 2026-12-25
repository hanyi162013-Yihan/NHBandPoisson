module

public import NHBandPoisson.CrossoverSourceCompactDecodedTraceZero
public import NHBandPoisson.CrossoverSourceShiftedAngularPathLimit

/-! Two source quadratics vanishing in probability can be combined
with the bounded nonzero-center linear coefficients. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_measureReal_norm_crossoverSource_linearCombination_gt
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
    [∀ j, IsFiniteMeasure (ν j)]
    (X Y : ∀ j, Ω j → ℂ) (a b : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hCoeff : ∀ᶠ j in atTop, ‖a j‖ ≤ C ∧ ‖b j‖ ≤ C)
    (hX : ∀ δ > 0, Tendsto (fun j ↦ (ν j).real {x | δ < ‖X j x‖}) atTop (𝓝 0))
    (hY : ∀ δ > 0, Tendsto (fun j ↦ (ν j).real {x | δ < ‖Y j x‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖a j * X j x + b j * Y j x‖}) atTop (𝓝 0) := by
  intro ε hε
  let d := (ε / 2) / (C + 1)
  have hd : 0 < d := div_pos (half_pos hε) (by positivity)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa only [add_zero] using (hX d hd).add (hY d hd))
  filter_upwards [hCoeff] with j hj
  let A : Set (Ω j) := {x | d < ‖X j x‖}
  let B : Set (Ω j) := {x | d < ‖Y j x‖}
  have hSet : {x | ε < ‖a j * X j x + b j * Y j x‖} ⊆ A ∪ B := by
    intro x hx
    by_contra h
    have hX' : ‖X j x‖ ≤ d := le_of_not_gt fun h' ↦ h (Or.inl h')
    have hY' : ‖Y j x‖ ≤ d := le_of_not_gt fun h' ↦ h (Or.inr h')
    have hp : C*d ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
      unfold d
      field_simp
    have hNorm : ‖a j * X j x + b j * Y j x‖ ≤ ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact (add_le_add
        ((mul_le_mul hj.1 hX' (norm_nonneg _) hC).trans hp)
        ((mul_le_mul hj.2 hY' (norm_nonneg _) hC).trans hp)).trans_eq (add_halves _)
    exact (not_lt_of_ge hNorm) hx
  exact (measureReal_mono hSet).trans (measureReal_union_le _ _)

end NHBandPoisson
