module

public import PeriodicBands.ProductEventFailureBudget
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Averaging many event witnesses instead of taking their union

If every sample in the event has at least k witnesses, Markov's inequality
charges their mean count divided by k. An outside failure is paid once.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable

theorem probability_le_of_many_witnesses {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E Bad : Set Ω) (W : ι → Set Ω)
    (hW : ∀ i, MeasurableSet (W i)) {k : ℕ} (hk : 0 < k)
    (hCount : ∀ x ∈ E, x ∉ Bad → k ≤ (Finset.univ.filter (fun i => x ∈ W i)).card) :
    μ.real E ≤ μ.real Bad + (∑ i, μ.real (W i)) / k := by
  classical
  let X := fun x : Ω => ∑ i : ι, (W i).indicator (fun _ => (1 : ℝ)) x
  have hIntEach (i : ι) : Integrable ((W i).indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const _).indicator (hW i)
  have hInt : Integrable X μ := integrable_finsetSum _ (fun i _ => hIntEach i)
  have hNonneg (x : Ω) : 0 ≤ X x := by
    exact Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => by norm_num) x)
  have hMean : (∫ x, X x ∂μ) = ∑ i, μ.real (W i) := by
    rw [integral_finsetSum _ (fun i _ => hIntEach i)]
    apply Finset.sum_congr rfl
    intro i _
    simp [integral_indicator_const, hW i]
  have hValue (x : Ω) : X x = ((Finset.univ.filter (fun i => x ∈ W i)).card : ℝ) := by
    simp only [X, Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hNonneg) hInt (k : ℝ)
  rw [hMean] at hMark
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hProb : μ.real {x | (k : ℝ) ≤ X x} ≤ (∑ i, μ.real (W i)) / k := by
    apply (le_div_iff₀ hkR).mpr
    simpa only [mul_comm] using hMark
  have hSub : E ⊆ Bad ∪ {x | (k : ℝ) ≤ X x} := by
    intro x hx
    by_cases hBad : x ∈ Bad
    · exact Or.inl hBad
    · apply Or.inr
      simp only [Set.mem_ofPred_eq, hValue]
      exact_mod_cast hCount x hx hBad
  exact (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hProb))

end PeriodicBands
