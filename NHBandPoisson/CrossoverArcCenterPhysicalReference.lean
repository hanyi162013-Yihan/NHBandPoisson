module

public import NHBandPoisson.CrossoverArcPhysicalLogReference
public import NHBandPoisson.CrossoverArcCenterSourceScale

/-! The center ideal border in its finite physical reference variables
with the actual microscopic source scale. -/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcCenterIdealReferenceValue {l : ℕ} (W : ℝ) (w : ℂ) (d : ℝ) (m : ℤ)
    (b : RingIncrements (l+1)) (z : Fin (l+1)→ℝ) : ℂ :=
  let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let t : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)*w
  let y (i : Fin (l+1)) := crossoverRankOneScalarReference 0 W z i+crossoverRankOneWindingMean (l+1) m
  (crossoverRankOnePhysicalReciprocalJacobian b.val:ℂ)*
    (crossoverArcIdealForwardPhysicalBorder b.val y g t).det/(3/2:ℂ)

theorem crossoverArcCenterIdealReferenceValue_eq_sampled {l : ℕ} {W : ℝ} (hW : 0<W)
    (w : ℂ) (d : ℝ) (m : ℤ) (b : RingIncrements (l+1)) (z : Fin (l+1)→ℝ) :
    let x := (ringIncrementPathReadout (l+1) 1 b,crossoverRankOneScalarReferencePath 0 W z+crossoverWindingPath m)
    let c := crossoverArcCenterCoupling ((l+1:ℝ)/W) w
    crossoverArcCenterIdealReferenceValue W w d m b z=
      crossoverArcSampledPathBorder c.1 c.2 d (crossoverArcLogAngleFields x) l := by
  intro x c
  let L := (l+1:ℝ)
  let t : ℂ := ((Real.sqrt (L*W))⁻¹:ℝ)*w
  let δ : ℂ := 1/((l+1:ℕ):ℂ)
  have h := det_crossoverArcIdealForwardPhysicalBorder_eq_logReference 0 W b z m d t
  change crossoverArcCenterIdealReferenceValue W w d m b z=
    crossoverArcSampledPathBorder (-t/δ) (-((3/2:ℂ)*conj t)/δ) d
      (crossoverArcLogAngleFields x) l at h
  have hδ : ((1/L:ℝ):ℂ)=δ := by
    dsimp only [L,δ]
    push_cast
    rfl
  have hScale := crossoverArcCenterCoupling_physical (L:=L) (by dsimp only [L]; positivity) hW w
  change (-t/((1/L:ℝ):ℂ),-((3/2:ℂ)*conj t)/((1/L:ℝ):ℂ))=c at hScale
  rw [hδ] at hScale
  rw [← hScale]
  exact h

end NHBandPoisson
