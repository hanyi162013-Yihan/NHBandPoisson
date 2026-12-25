module

public import PeriodicBands.IndependentSelectorRetention

/-! # Averaging the conditional scalar bound over independent selectors -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem fair_count_bound_on_retention {m n : ℝ} (hm : 0 < m) (hn : 0 ≤ n)
    (hRet : m / 2 ≤ n) : Real.sqrt 2 / Real.sqrt (n + 1) ≤ 2 / Real.sqrt m := by
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 hm)).2
  have hSq : 2 * m ≤ 4 * (n + 1) := by linarith
  have h := Real.sqrt_le_sqrt hSq
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
  norm_num at h
  exact h

theorem average_selector_concentration_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (q : (ι → Bool) → ℝ)
    (hq1 : ∀ σ, q σ ≤ 1)
    (hqSmall : ∀ σ, q σ ≤ Real.sqrt 2 / Real.sqrt ((selectedCoordinateSet σ).card + 1)) :
    (∫ σ, q σ ∂EllipticLaw.subsetSamplingMeasure p) ≤
      4 * (1 - (p : ℝ)) / ((p : ℝ) * Fintype.card ι) +
        2 / Real.sqrt ((p : ℝ) * Fintype.card ι) := by
  classical
  let B : Set (ι → Bool) := {σ | ((selectedCoordinateSet σ).card : ℝ) < (p : ℝ) * Fintype.card ι / 2}
  let C : ℝ := 2 / Real.sqrt ((p : ℝ) * Fintype.card ι)
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : MeasurableSet B := (Set.toFinite _).measurableSet
  have hDom : Integrable (fun σ => C + B.indicator (fun _ => (1 : ℝ)) σ)
      (EllipticLaw.subsetSamplingMeasure p) :=
    (integrable_const _).add ((integrable_const _).indicator hB)
  have hPoint (σ : ι → Bool) : q σ ≤ C + B.indicator (fun _ => (1 : ℝ)) σ := by
    by_cases hσ : σ ∈ B
    · rw [Set.indicator_of_mem hσ]
      linarith [hq1 σ]
    · rw [Set.indicator_of_notMem hσ, add_zero]
      have hRet : (p : ℝ) * Fintype.card ι / 2 ≤ (selectedCoordinateSet σ).card := le_of_not_gt hσ
      exact (hqSmall σ).trans (fair_count_bound_on_retention (mul_pos hp hn) (by positivity) hRet)
  have hInt : Integrable q (EllipticLaw.subsetSamplingMeasure p) :=
    (MemLp.of_discrete (p := (1 : ENNReal))).integrable (by norm_num)
  have h := integral_mono hInt hDom hPoint
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),
    integral_const, probReal_univ, one_smul, integral_indicator_const (1 : ℝ) hB,
    smul_eq_mul, mul_one] at h
  have hRet := independent_selector_retention (ι := ι) p hp
  change (EllipticLaw.subsetSamplingMeasure p).real B ≤ _ at hRet
  exact h.trans ((add_le_add le_rfl hRet).trans_eq (by dsimp [C]; ring))

end PeriodicBands
