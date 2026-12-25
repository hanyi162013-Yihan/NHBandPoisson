module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A measurable extension of the identity on the open unit interval
that supplies positive distribution parameters everywhere. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def unitIntervalInteriorLevel (s : ℝ) : ℝ :=
  if s ∈ Ioo (0:ℝ) 1 then s else 1/2

theorem unitIntervalInteriorLevel_mem (s : ℝ) : unitIntervalInteriorLevel s ∈ Ioo (0:ℝ) 1 := by
  unfold unitIntervalInteriorLevel
  split_ifs with h
  · exact h
  · constructor <;> norm_num

theorem unitIntervalInteriorLevel_eq {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    unitIntervalInteriorLevel s = s :=
  ite_eq_left hs

theorem measurable_unitIntervalInteriorLevel : Measurable unitIntervalInteriorLevel :=
  Measurable.ite measurableSet_Ioo measurable_id measurable_const

end NHBandPoisson
