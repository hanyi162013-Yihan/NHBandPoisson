module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Tactic.Linarith

/-! A Bernoulli count and the Poisson count of the same mean differ
in total variation by at most the square of the mean. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 800000 in
theorem abs_bernoulliMeasure_sub_poissonMeasure_real_le (p : Set.Icc (0:ℝ) 1) (S : Set ℕ) :
    |(bernoulliMeasure (1:ℕ) 0 p).real S-(poissonMeasure (unitInterval.toNNReal p)).real S|≤(p:ℝ)^2 := by
  let u : ℝ := p
  let P := bernoulliMeasure (1:ℕ) 0 p
  let Q := poissonMeasure (unitInterval.toNNReal p)
  have hu : 0≤u := p.property.1
  have h0 : Q.real {0}=Real.exp (-u) := by
    unfold Q
    rw [poissonMeasure_real_singleton]
    simp [u]
  have h1 : Q.real {1}=Real.exp (-u)*u := by
    unfold Q
    rw [poissonMeasure_real_singleton]
    simp [u]
  have hZero : 1-u≤Real.exp (-u) := by linarith only [Real.add_one_le_exp (-u)]
  have hOne : u-Real.exp (-u)*u≤u^2 := by
    calc
      _=u*(1-Real.exp (-u)) := by ring
      _≤u*u := mul_le_mul_of_nonneg_left (by linarith only [hZero]) hu
      _=_ := (pow_two _).symm
  have hUp (E : Set ℕ) : P.real E-Q.real E≤u^2 := by
    have hE : MeasurableSet E := E.to_countable.measurableSet
    by_cases hE₁ : 1∈E <;> by_cases hE₀ : 0∈E
    · have he : ({0}∪{1}:Set ℕ)⊆E :=
        union_subset (singleton_subset_iff.mpr hE₀) (singleton_subset_iff.mpr hE₁)
      have hBoth := measureReal_mono (μ:=Q) he (measure_ne_top _ _)
      rw [measureReal_union (disjoint_singleton.mpr (by decide : (0:ℕ)≠1)) (measurableSet_singleton _),
        h0,h1] at hBoth
      unfold P
      rw [bernoulliMeasure_real_apply_of_mem_of_mem p hE hE₁ hE₀]
      linarith only [hBoth,hZero,hOne]
    · have hAtLeast := measureReal_mono (μ:=Q) (singleton_subset_iff.mpr hE₁) (measure_ne_top _ _)
      rw [h1] at hAtLeast
      unfold P
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem p hE hE₁ hE₀]
      linarith only [hAtLeast,hOne]
    · have hAtLeast := measureReal_mono (μ:=Q) (singleton_subset_iff.mpr hE₀) (measure_ne_top _ _)
      rw [h0] at hAtLeast
      unfold P
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem p hE hE₁ hE₀]
      linarith only [hAtLeast,hZero,sq_nonneg u]
    · unfold P
      rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p hE hE₁ hE₀]
      linarith only [measureReal_nonneg (μ:=Q) (s:=E),sq_nonneg u]
  change |P.real S-Q.real S|≤u^2
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hCompl := hUp Sᶜ
  simp only [measureReal_compl hS,probReal_univ] at hCompl
  exact abs_le.mpr ⟨by linarith only [hCompl],hUp S⟩

end NHBandPoisson
