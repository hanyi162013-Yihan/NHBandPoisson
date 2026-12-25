module

public import NHBandPoisson.GinibrePhysicalGradeZeroMeasurable

/-! The triangular Schur action as a jointly measurable weight. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "F" => Fin (k+1)
local notation "B" => FlagLowerEntry (k+1)

def ginibreRingPhysicalSchurTriangularWeight (x : X) (a : ℂ) (z : F → ℂ) (W : ℝ) (t : B → ℂ) : ℝ :=
  let T := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
  Real.exp (-(W*ginibreRingPhysicalSchurCost x T+W*ginibreRingPhysicalSchurMixedError a x T))

end NHBandPoisson
