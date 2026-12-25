module

public import NHBandPoisson.RealDensityDerivativeSupport
public import NHBandPoisson.DerivativeSignChanges

/-! Every positive derivative order changes sign for a probability
density supported on the nonnegative half-line. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson.RealDensityDerivativeChain

theorem exists_pos_value_ne_zero {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℕ}
    (D : RealDensityDerivativeChain P m) (hP : ∀ᵐ x ∂P, 0 ≤ x) {j : ℕ} (hj : j ≤ m) :
    ∃ x > (0:ℝ), D.value j x ≠ 0 := by
  induction j with
  | zero =>
    by_contra! h
    have hZ : D.value 0 = 0 := by
      funext x
      by_cases hx : 0 < x
      · exact h x hx
      · exact D.value_eq_zero_of_nonpos hP hj (le_of_not_gt hx)
    have he := D.measure_eq_withDensity
    rw [hZ] at he
    have hZero : P = 0 := he.trans (by simp)
    have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hZero
    simpa using h
  | succ k hk =>
    obtain ⟨x,hx,hDx⟩ := hk (by omega)
    obtain ⟨⟨t,ht,hDt⟩,_⟩ := exists_positive_derivative_both_signs_of_zero_ends
      (D.hasDeriv k (by omega)) (D.value_eq_zero_of_nonpos hP (by omega) le_rfl)
      (D.tendsto_value_atTop_zero (by omega)) hx hDx
    exact ⟨t,ht,hDt.ne'⟩

theorem exists_pos_value_both_signs {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℕ}
    (D : RealDensityDerivativeChain P m) (hP : ∀ᵐ x ∂P, 0 ≤ x) {j : ℕ} (hj : j < m) :
    (∃ x > (0:ℝ), 0 < D.value (j+1) x) ∧ (∃ x > (0:ℝ), D.value (j+1) x < 0) := by
  obtain ⟨x,hx,hDx⟩ := D.exists_pos_value_ne_zero hP hj.le
  exact exists_positive_derivative_both_signs_of_zero_ends (D.hasDeriv j hj)
    (D.value_eq_zero_of_nonpos hP hj.le le_rfl) (D.tendsto_value_atTop_zero hj.le) hx hDx

end NHBandPoisson.RealDensityDerivativeChain
