module

public import NHBandPoisson.CrossoverCenterPhysicalLeftDeterminantLimit

/-! The ordinary chart bounds on the compact logarithms and the closed
positive increments can be transferred together as one measurable event. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "V" => (J×(F×F)→ℝ)
local notation "X" => (Fin l→HermitianMatrixCoordinates (k+1))

def crossoverCenterPhysicalChartComplement {Ω : Type*}
    (Z : Ω→V) (x : Ω→X) (s : ℝ) : Set Ω :=
  {ω | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z ω))≠1 ∨
    ∃ i, s<‖ginibreCyclicCoordinateMatrix (Z ω) i‖ ∨
      s<ginibreFrameCoordinateSize (ginibreFrameCloseCoordinates (x ω) i)}

set_option maxHeartbeats 2600000 in
theorem measurableSet_crossoverCenterPhysicalChartComplement
    {Ω : Type*} [MeasurableSpace Ω] {Z : Ω→V} {x : Ω→X}
    (hZ : Measurable Z) (hx : Measurable x) (s : ℝ) :
    MeasurableSet (crossoverCenterPhysicalChartComplement Z x s) := by
  let γ (ω : Ω) := crossoverCompactDecodedChartIncrements (Z ω)
  have hγ : Measurable γ := measurable_crossoverCompactDecodedChartIncrements.comp hZ
  have hProduct : Measurable (fun ω ↦ ginibreOrderedFinProduct (γ ω)) :=
    (measurable_ginibreOrderedFinProduct (l+1)).comp hγ
  have hClosed : MeasurableSet {ω | ginibreOrderedFinProduct (γ ω)≠1} :=
    (measurableSet_eq_fun hProduct measurable_const).compl
  have hY := measurable_crossoverCenterAngularChartMatrix hZ
  have hPos (i : J) : Measurable (fun ω ↦ ginibreFrameCoordinateSize (ginibreFrameCloseCoordinates (x ω) i)) := by
    let f (ω : Ω) : X×(J→HermitianMatrixCoordinates (k+1)) := (x ω,0)
    let g (z : X×(J→HermitianMatrixCoordinates (k+1))) : ℝ := @crossoverCenterClosedFrameSize k l z i
    have hf : Measurable f := hx.prodMk measurable_const
    have hg : Measurable g := measurable_crossoverCenterClosedFrameSize k l i
    have hm : Measurable (g ∘ f) := hg.comp hf
    change Measurable (g ∘ f)
    exact hm
  have hBox (i : J) : MeasurableSet {ω | s<‖ginibreCyclicCoordinateMatrix (Z ω) i‖ ∨
      s<ginibreFrameCoordinateSize (ginibreFrameCloseCoordinates (x ω) i)} :=
    (measurableSet_lt measurable_const ((measurable_pi_apply i).comp hY).norm).union
      (measurableSet_lt measurable_const (hPos i))
  let A : Set Ω := {ω | ginibreOrderedFinProduct (γ ω)≠1}
  let B (i : J) : Set Ω := {ω | s<‖ginibreCyclicCoordinateMatrix (Z ω) i‖ ∨
    s<ginibreFrameCoordinateSize (ginibreFrameCloseCoordinates (x ω) i)}
  have he : crossoverCenterPhysicalChartComplement Z x s=A∪⋃ i,B i := by
    ext ω
    simp only [crossoverCenterPhysicalChartComplement,mem_setOf_eq,mem_union,mem_iUnion,A,B,γ]
  rw [he]
  exact hClosed.union (MeasurableSet.iUnion hBox)

end NHBandPoisson
