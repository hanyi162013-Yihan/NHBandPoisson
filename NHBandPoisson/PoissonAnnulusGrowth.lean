module

public import NHBandPoisson.PoissonRadialDistinctness
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The annulus construction has explicit rates and almost surely
only finitely many empty integer annuli. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal Topology

namespace NHBandPoisson.PlanarPoissonWindow

theorem rate_eq_annulusArea (m : ℕ) : (rate m : ℝ) = Real.pi * (2 * (m : ℝ) + 1) := by
  have he : region m = ball (0 : ℂ) ((m : ℝ) + 1) \ ball (0 : ℂ) m := by
    ext z
    simp only [region, mem_ofPred_eq, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt]
    exact and_comm
  have hSmall (r : ℝ) : (volume : Measure ℂ).real (ball 0 r) = Real.pi * (max r 0) ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal', ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  have hFin : (volume : Measure ℂ) (ball 0 ((m : ℝ) + 1)) ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : ℂ) _).measure_lt_top.ne (measure_mono ball_subset_closedBall)
  change (volume : Measure ℂ).real (region m) = _
  rw [he, measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball hFin, hSmall, hSmall,
    max_eq_left (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), max_eq_left (Nat.cast_nonneg m)]
  ring

theorem map_law_count (m : ℕ) : (law m).map Prod.fst = poissonMeasure (rate m) := by
  rw [law, Measure.map_fst_prod, measure_univ, one_smul]

end NHBandPoisson.PlanarPoissonWindow

namespace NHBandPoisson.PlanarPoissonSample

open PlanarPoissonWindow (rate)

theorem map_law_annulusCount (m : ℕ) :
    law.map (fun x ↦ (x m).1) = poissonMeasure (rate m) := by
  change law.map (Prod.fst ∘ (fun x ↦ x m)) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply m), law, Measure.infinitePi_map_eval]
  exact PlanarPoissonWindow.map_law_count m

theorem ae_eventually_annulusCount_pos : ∀ᵐ x ∂law, ∀ᶠ m in atTop, 0 < (x m).1 := by
  let E (m : ℕ) : Set State := {x | (x m).1 = 0}
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-Real.pi))
  let q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * Real.pi)))
  have hProb (m : ℕ) : law (E m) = c * q ^ m := by
    have hM : Measurable (fun x : State ↦ (x m).1) := measurable_fst.comp (measurable_pi_apply m)
    change law ((fun x : State ↦ (x m).1) ⁻¹' {0}) = _
    rw [← Measure.map_apply hM (measurableSet_singleton 0), map_law_annulusCount,
      poissonMeasure_singleton, PlanarPoissonWindow.rate_eq_annulusArea, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one]
    have hExp : -(Real.pi * (2 * (m : ℝ) + 1)) = -Real.pi + (m : ℝ) * (-(2 * Real.pi)) := by ring
    rw [hExp, Real.exp_add, Real.exp_nat_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_pow (Real.exp_pos _).le]
  have hQ : q < 1 := by
    change ENNReal.ofReal (Real.exp (-(2 * Real.pi))) < 1
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one, Real.exp_lt_one_iff]
    linarith only [Real.pi_pos]
  have hSum : (∑' m, law (E m)) ≠ ∞ := by
    simp_rw [hProb]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hQ).ne')
  filter_upwards [ae_eventually_notMem hSum] with x hx
  exact hx.mono fun m hm ↦ Nat.pos_of_ne_zero hm

end NHBandPoisson.PlanarPoissonSample
