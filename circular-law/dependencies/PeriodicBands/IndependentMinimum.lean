module

public import PeriodicBands.IndependentDeepCuts
public import Mathlib.Probability.Independence.Integration

/-! # Independent minima: the forward implication in (3.9)

A positive fractional moment gives an integrable minimum of sufficiently many
independent original losses. The reverse implication is not assumed here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

def independentMinimumLoss (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ⨅ i : Fin (n + 1), nearZeroLoss (x i)

theorem independentMinimumLoss_measurable (n : ℕ) : Measurable (independentMinimumLoss n) := by
  apply Measurable.iInf
  intro i
  exact nearZeroLoss_measurable.comp (measurable_pi_apply i)

theorem independentMinimumLoss_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Fin (n + 1) => μ))
      {x | ENNReal.ofReal t ≤ independentMinimumLoss n x} = nearZeroTail μ t ^ (n + 1) := by
  have hSet : {x | ENNReal.ofReal t ≤ independentMinimumLoss n x} = deepPacket (n + 1) t := by
    ext x
    simp only [independentMinimumLoss, Set.mem_setOf_eq, le_iInf_iff, deepPacket]
  rw [hSet, deepPacket_probability]

theorem minimum_le_product_fractional_majorants (n : ℕ) {α : ℝ}
    (hα : 0 ≤ α) (hExp : 1 ≤ α * (n + 1 : ℕ)) (x : Fin (n + 1) → ℝ) :
    independentMinimumLoss n x ≤ ∏ i : Fin (n + 1), max 1 (nearZeroLoss (x i) ^ α) := by
  let m := independentMinimumLoss n x
  have hProdOne : (1 : ℝ≥0∞) ≤ ∏ i : Fin (n + 1), max 1 (nearZeroLoss (x i) ^ α) := by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod' (s := Finset.univ) (fun i _ => (le_max_left 1 (nearZeroLoss (x i) ^ α))))
  by_cases hm : m ≤ 1
  · exact hm.trans hProdOne
  · have hm1 : 1 ≤ m := (lt_of_not_ge hm).le
    have hPow : m ≤ (m ^ α) ^ (n + 1) := by
      have h := ENNReal.rpow_le_rpow_of_exponent_le hm1 hExp
      simpa only [ENNReal.rpow_one, ENNReal.rpow_mul, ENNReal.rpow_natCast] using h
    apply hPow.trans
    calc
      _ = ∏ _i : Fin (n + 1), m ^ α := by simp
      _ ≤ _ := Finset.prod_le_prod' (fun i _ =>
        (ENNReal.rpow_le_rpow (iInf_le (fun j => nearZeroLoss (x j)) i) hα).trans (le_max_right _ _))

theorem fractional_majorant_integral_finite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hfin : HasFiniteNearZeroMoment μ α) :
    (∫⁻ x, max 1 (nearZeroLoss x ^ α) ∂μ) < ⊤ := by
  calc
    _ ≤ ∫⁻ x, 1 + nearZeroLoss x ^ α ∂μ := lintegral_mono (fun x =>
      max_le (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_left bot_le))
    _ = 1 + ∫⁻ x, nearZeroLoss x ^ α ∂μ := by rw [lintegral_add_left measurable_const]; simp
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by simp, hfin⟩

theorem fractional_moment_gives_integrable_independent_minimum
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hMoment : HasSomeNearZeroMoment μ) :
    ∃ n : ℕ, (∫⁻ x, independentMinimumLoss n x ∂Measure.pi (fun _ : Fin (n + 1) => μ)) < ⊤ := by
  obtain ⟨α, hα, hfin⟩ := hMoment
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / α)
  have hExp : 1 ≤ α * (n + 1 : ℕ) := by
    have h := (div_lt_iff₀ hα).mp hn
    push_cast
    nlinarith
  let g : ℝ → ℝ≥0∞ := fun x => max 1 (nearZeroLoss x ^ α)
  have hg : Measurable g := measurable_const.max (nearZeroLoss_measurable.pow_const α)
  have hgi : (∫⁻ x, g x ∂μ) < ⊤ := fractional_majorant_integral_finite μ hfin
  have hIndep := iIndepFun_pi (μ := fun _ : Fin (n + 1) => μ)
    (X := fun _ => g) (fun _ => hg.aemeasurable)
  refine ⟨n, lt_of_le_of_lt (lintegral_mono (minimum_le_product_fractional_majorants n hα.le hExp)) ?_⟩
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hIndep
    (fun i => hg.comp (measurable_pi_apply i))]
  apply ENNReal.prod_lt_top
  intro i hi
  rw [(measurePreserving_eval (fun _ : Fin (n + 1) => μ) i).lintegral_comp hg]
  exact hgi

theorem independentMinimumLoss_eq_top_iff (n : ℕ) (x : Fin (n + 1) → ℝ) :
    independentMinimumLoss n x = ⊤ ↔ ∀ i, x i = 0 := by
  simp only [independentMinimumLoss, iInf_eq_top, nearZeroLoss_eq_top_iff]

theorem atom_zero_independent_minimum_infinite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hAtom : μ {0} ≠ 0) (n : ℕ) :
    (∫⁻ x, independentMinimumLoss n x ∂Measure.pi (fun _ : Fin (n + 1) => μ)) = ⊤ := by
  apply lintegral_eq_top_of_measure_eq_top_ne_zero (independentMinimumLoss_measurable n).aemeasurable
  have hSet : {x | independentMinimumLoss n x = ⊤} =
      Set.pi Set.univ (fun _ : Fin (n + 1) => ({0} : Set ℝ)) := by
    ext x
    simp only [Set.mem_setOf_eq, independentMinimumLoss_eq_top_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_singleton_iff, forall_const]
  rw [hSet, Measure.pi_pi]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using pow_ne_zero (n + 1) hAtom

theorem finite_independent_minimum_no_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (hfin : (∫⁻ x, independentMinimumLoss n x ∂Measure.pi (fun _ : Fin (n + 1) => μ)) < ⊤) :
    μ {0} = 0 := by
  by_contra hAtom
  rw [atom_zero_independent_minimum_infinite μ hAtom n] at hfin
  exact (lt_irrefl _) hfin

end PeriodicBands
