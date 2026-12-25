module

public import NHBandPoisson.CrossoverArcSampledPathLimit
public import NHBandPoisson.CrossoverRankOneSpatialOverlap

/-! The fields used by the arc determinant are continuous functions of
the positive mass profile and the angular path on a retained chart. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "PC" => C(unitInterval,ℂ)

def crossoverArcClippedLogPath (a : ℝ) (ha : 0<a) (f : P) : P :=
  (⟨fun x ↦ Real.log (max a x),
    (continuous_const.max continuous_id).log (fun _ ↦ (ha.trans_le (le_max_left _ _)).ne')⟩ :
      C(ℝ,ℝ)).comp f

theorem continuous_crossoverArcClippedLogPath (a : ℝ) (ha : 0<a) :
    Continuous (crossoverArcClippedLogPath a ha) :=
  ContinuousMap.continuous_postcomp _

def crossoverArcMassAngleFields (a : ℝ) (ha : 0<a) (x : P×P) : PC×PC :=
  let z := crossoverComplexLogPath (crossoverArcClippedLogPath a ha x.1) x.2
  (crossoverComplexExpPath z,crossoverComplexExpPath (-z))

theorem continuous_crossoverArcMassAngleFields (a : ℝ) (ha : 0<a) :
    Continuous (crossoverArcMassAngleFields a ha) := by
  let z (x : P×P) := crossoverComplexLogPath (crossoverArcClippedLogPath a ha x.1) x.2
  have hz : Continuous z := continuous_crossoverComplexLogPath.comp
    (((continuous_crossoverArcClippedLogPath a ha).comp continuous_fst).prodMk continuous_snd)
  exact (continuous_crossoverComplexExpPath.comp hz).prodMk
    (continuous_crossoverComplexExpPath.comp hz.neg)

theorem crossoverArcMassAngleFields_apply (a : ℝ) (ha : 0<a) (x : P×P) (u : unitInterval) :
    let z : ℂ := (Real.log (max a (x.1 u)):ℂ)-(x.2 u:ℂ)*Complex.I
    ((crossoverArcMassAngleFields a ha x).1 u,(crossoverArcMassAngleFields a ha x).2 u)=
      (Complex.exp z,Complex.exp (-z)) := rfl

end NHBandPoisson
