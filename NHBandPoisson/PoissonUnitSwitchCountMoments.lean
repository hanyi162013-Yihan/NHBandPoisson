module

public import NHBandPoisson.PoissonLineSwitchUnitCounts
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Integer-window switch counts have uniform exponential tails
and hence finite second moments. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem real_poissonUnitSwitchCount_ge_le_simple_exp (a : ℝ) (k : ℕ) :
    law.real {p | k ≤ poissonUnitSwitchCount a p} ≤
      2*Real.exp (4*Real.pi)*Real.exp (-(k:ℝ)/16) := by
  by_cases hk : 64*Real.pi ≤ (k:ℝ)
  · have hTail : law.real {p | k ≤ poissonUnitSwitchCount a p} ≤
        Real.exp (-(k:ℝ)/16) + Real.exp (-(k:ℝ)/2) := by
      cases k with
      | zero =>
        push_cast at hk
        linarith [Real.pi_pos]
      | succ j =>
        have h := real_poissonUnitSwitchCount_ge_le_exponential a j (by
          simpa only [Nat.cast_succ] using hk)
        simpa only [Nat.succ_le_iff,Nat.cast_succ,Nat.cast_add,Nat.cast_one] using h
    have h₂ : Real.exp (-(k:ℝ)/2) ≤ Real.exp (-(k:ℝ)/16) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have he : 1 ≤ Real.exp (4*Real.pi) := Real.one_le_exp_iff.mpr (by positivity)
    calc
      _ ≤ Real.exp (-(k:ℝ)/16) + Real.exp (-(k:ℝ)/2) := hTail
      _ ≤ 2*Real.exp (-(k:ℝ)/16) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 2*Real.exp (4*Real.pi) by linarith)
        (Real.exp_nonneg _)
  · refine (measureReal_le_one : law.real {p | k ≤ poissonUnitSwitchCount a p} ≤ 1).trans ?_
    rw [mul_assoc,← Real.exp_add]
    have h := Real.one_le_exp_iff.mpr (by linarith [lt_of_not_ge hk] : 0 ≤ 4*Real.pi+(-(k:ℝ)/16))
    linarith

theorem lintegral_poissonUnitSwitchCount_exp_lt_top (a : ℝ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp ((poissonUnitSwitchCount a p:ℝ)/32)) ∂law) < ∞ := by
  let N := poissonUnitSwitchCount a
  let ν := law.map N
  let g (k : ℕ) := ENNReal.ofReal (Real.exp ((k:ℝ)/32))
  let C := 2*Real.exp (4*Real.pi)
  have hN : Measurable N := measurable_poissonUnitSwitchCount a
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).mpr inferInstance
  change (∫⁻ p,g (N p) ∂law) < ∞
  rw [← lintegral_map (Measurable.of_discrete : Measurable g) hN,lintegral_countable']
  have hSingle (k : ℕ) : ν {k} ≤ ENNReal.ofReal (C*Real.exp (-(k:ℝ)/16)) := by
    have hCompare : ν.real {k} ≤ law.real {p | k ≤ N p} := by
      rw [measureReal_def,show ν = law.map N from rfl,Measure.map_apply hN (measurableSet_singleton _)]
      refine measureReal_mono (μ := law) ?_ (measure_ne_top law _)
      intro p hp
      have he : N p = k := hp
      exact he.ge
    rw [← ofReal_measureReal (μ := ν) (s := {k})]
    exact ENNReal.ofReal_le_ofReal (hCompare.trans (real_poissonUnitSwitchCount_ge_le_simple_exp a k))
  have hSum : Summable (fun k : ℕ ↦ C*Real.exp (-(k:ℝ)/32)) := by
    apply Summable.mul_left
    convert Real.summable_exp_nat_mul_iff.mpr (show -(1/32:ℝ) < 0 by norm_num) using 1
    funext k
    congr 1
    ring
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C*Real.exp (-(k:ℝ)/32)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      calc
        g k * ν {k} ≤ g k * ENNReal.ofReal (C*Real.exp (-(k:ℝ)/16)) := by gcongr; exact hSingle k
        _ = _ := by
          rw [show g k = ENNReal.ofReal (Real.exp ((k:ℝ)/32)) from rfl,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1
          rw [mul_left_comm,← Real.exp_add,show (k:ℝ)/32 + -(k:ℝ)/16 = -(k:ℝ)/32 by ring]
    _ < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [C]; positivity) hSum]
      exact ENNReal.ofReal_lt_top

theorem measurable_real_poissonUnitSwitchCount (a : ℝ) :
    Measurable (fun p ↦ (poissonUnitSwitchCount a p:ℝ)) :=
  (Measurable.of_discrete : Measurable (fun k : ℕ ↦ (k:ℝ))).comp (measurable_poissonUnitSwitchCount a)

theorem memLp_real_poissonUnitSwitchCount (a : ℝ) :
    MemLp (fun p ↦ (poissonUnitSwitchCount a p:ℝ)) 2 law := by
  let N (p : State) : ℝ := poissonUnitSwitchCount a p
  have hN : Measurable N := measurable_real_poissonUnitSwitchCount a
  apply (memLp_two_iff_integrable_sq hN.aestronglyMeasurable).mpr
  refine ⟨(hN.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ sq_nonneg (N p))]
  have hSquare (x : ℝ) (hx : 0 ≤ x) : x^2 ≤ 4096*Real.exp (x/32) := by
    have hB : x/64 ≤ Real.exp (x/64) := by linarith [Real.add_one_le_exp (x/64)]
    have hSq := pow_le_pow_left₀ (div_nonneg hx (by norm_num : (0:ℝ) ≤ 64)) hB 2
    rw [pow_two (Real.exp (x/64)),← Real.exp_add,show x/64+x/64 = x/32 by ring] at hSq
    nlinarith
  have hE : Measurable (fun p ↦ ENNReal.ofReal (Real.exp (N p/32))) :=
    (Real.continuous_exp.measurable.comp (hN.div_const _)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal 4096 * ENNReal.ofReal (Real.exp (N p/32)) ∂law := by
      apply lintegral_mono
      intro p
      change ENNReal.ofReal (N p ^ 2) ≤ ENNReal.ofReal 4096 * ENNReal.ofReal (Real.exp (N p/32))
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hSquare (N p) (Nat.cast_nonneg _))
    _ < ∞ := by
      rw [lintegral_const_mul _ hE]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_poissonUnitSwitchCount_exp_lt_top a)

end PlanarPoissonSample

end NHBandPoisson
