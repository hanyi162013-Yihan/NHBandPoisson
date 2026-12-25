module

public import PeriodicBands.OriginalRealScalarSmallBall

/-! # The square-root scalar concentration rate for the original fixed law -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem selector_error_le_sqrt_rate (p : unitInterval) (hp : 0 < (p : ℝ))
    {k : ℕ} (hk : 0 < k) :
    4 * (1 - (p : ℝ)) / ((p : ℝ) * k) + 2 / Real.sqrt ((p : ℝ) * k) ≤
      (4 * (1 - (p : ℝ)) / (p : ℝ) + 2 / Real.sqrt (p : ℝ)) / Real.sqrt k := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  have hA : 0 ≤ 4 * (1 - (p : ℝ)) / (p : ℝ) := by positivity
  have hRoot : Real.sqrt (k : ℝ) ≤ k := by
    have hSq := Real.sq_sqrt hk0.le
    have hNon := Real.sqrt_nonneg (k : ℝ)
    nlinarith
  have hDiv := div_le_div_of_nonneg_left hA (Real.sqrt_pos.2 hk0) hRoot
  calc
    _ = (4 * (1 - (p : ℝ)) / (p : ℝ)) / k + (2 / Real.sqrt (p : ℝ)) / Real.sqrt k := by
      rw [Real.sqrt_mul hp.le]
      field_simp
    _ ≤ _ := by rw [add_div]; exact add_le_add hDiv le_rfl

theorem RealEntryLaw.real_scalar_smallBall_sqrt_bound (L : RealEntryLaw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ k : ℕ, 0 < k → ∀ a : Fin k → ℝ, ∀ β u : ℝ, 0 < β → (∀ i, β ≤ |a i|) →
      (Measure.pi (fun _ : Fin k => L.law)).real {x | |realLinearForm a x - u| < c * β} ≤
        C / Real.sqrt k := by
  obtain ⟨δ, p, hδ, hp, hBound⟩ := L.original_real_scalar_smallBall
  let C := 4 * (1 - (p : ℝ)) / (p : ℝ) + 2 / Real.sqrt (p : ℝ)
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ / 2, C, by positivity, hC, ?_⟩
  intro k hk a β u hβ ha
  have h := (hBound k hk a β u hβ ha).trans (selector_error_le_sqrt_rate p hp hk)
  have hRadius : (δ / 2) * β = β * δ / 2 := by ring
  rw [hRadius]
  exact h

end PeriodicBands
