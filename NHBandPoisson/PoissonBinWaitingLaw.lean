module

public import NHBandPoisson.PoissonRadialAreaBins
public import NHBandPoisson.BernoulliSuccessGaps
public import NHBandPoisson.ExponentialRounding

/-! The waiting counts between successive occupied Poisson bins
have the joint law of independent rounded unit exponentials. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonBinOccupancyLaw_false_lt_one {h : ℝ} (hh : 0 < h) :
    poissonBinOccupancyLaw h {false} < 1 := by
  rw [poissonBinOccupancyLaw_false hh, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr hh

theorem map_infinitePi_binFirstSuccess_eq_expRounding {h : ℝ} (hh : 0 < h) :
    (Measure.infinitePi (fun _ : ℕ ↦ poissonBinOccupancyLaw h)).map binaryFirstSuccess =
      (expMeasure 1).map (roundedExponentialCount h) := by
  apply Measure.ext_of_singleton
  intro n
  rw [map_infinitePi_binaryFirstSuccess_singleton (poissonBinOccupancyLaw_false_lt_one hh),
    expMeasure_one_map_roundedExponentialCount_singleton hh,
    poissonBinOccupancyLaw_false hh, poissonBinOccupancyLaw_true hh]
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le _),
    ← Real.exp_nat_mul]
  congr 2
  ring

def binWaitingCounts (h : ℝ) (x : State) (j : ℕ) : ℕ :=
  binarySuccessGaps (radialAreaBinOccupied h x) j

theorem measurable_radialAreaBinOccupied (h : ℝ) : Measurable (radialAreaBinOccupied h) :=
  Measurable.of_eval fun j ↦ Measurable.of_discrete.comp
    ((measurable_pi_apply j).comp (measurable_radialAreaBinCounts h))

theorem measurable_binWaitingCounts (h : ℝ) : Measurable (binWaitingCounts h) :=
  measurable_binarySuccessGaps.comp (measurable_radialAreaBinOccupied h)

theorem map_law_binWaitingCounts_prefix {h : ℝ} (hh : 0 < h) (k : ℕ) :
    law.map (fun x (j : Fin k) ↦ binWaitingCounts h x j.val) =
      (Measure.pi (fun _ : Fin k ↦ expMeasure 1)).map (fun a j ↦ roundedExponentialCount h (a j)) := by
  let F (u : ℕ → Bool) (j : Fin k) := binarySuccessGaps u j.val
  have hF : Measurable F := Measurable.of_eval fun j ↦
    (measurable_pi_apply j.val).comp measurable_binarySuccessGaps
  have hProb : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hMap : ∀ j : Fin k, IsProbabilityMeasure ((expMeasure 1).map (roundedExponentialCount h)) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff (measurable_roundedExponentialCount h).aemeasurable).mpr hProb
  change law.map (F ∘ radialAreaBinOccupied h) = _
  rw [← Measure.map_map hF (measurable_radialAreaBinOccupied h), map_law_radialAreaBinOccupied hh,
    map_infinitePi_binarySuccessGaps_prefix (poissonBinOccupancyLaw_false_lt_one hh),
    Measure.pi_map_pi (fun _ ↦ (measurable_roundedExponentialCount h).aemeasurable)]
  simp only [map_infinitePi_binFirstSuccess_eq_expRounding hh]

end NHBandPoisson.PlanarPoissonSample
