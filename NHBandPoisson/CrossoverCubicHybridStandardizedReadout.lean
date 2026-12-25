module

public import NHBandPoisson.CrossoverCubicHybridComponentReadout

/-! Standardized real parts of the current hybrid agree, up to their
orientation signs, with the free coordinate and the actual correction. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

def crossoverStandardizedDriverHybridComponent {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ)
    (p : P[n,r]) (i : Fin (n + 1)) (a : GinibreHermitianComponent r) : ℂ :=
  (s : ℂ) * crossoverFrameComplexComponent (crossoverFrameDriverShearHybrid K cutoff p i) a

theorem crossoverStandardizedDriverHybridComponent_current_readouts {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ)
    (p : P[n,k+1+m]) (i : Fin (n + 1)) (b : Fin k) (a : GinibreHermitianComponent (k + 1 + m))
    (ha : crossoverFrameComplexComponentShear a = some (crossoverFrameDriverShearEntry k b m)) (d : Fin 2) :
    let S := crossoverFrameCurrentShearSplit n k m
    let y := crossoverFrameOtherFrozenDriverReadout K (S p).1
    let z := (S p).2
    let f := crossoverStandardizedDriverHybridComponent K s k p i a
    let g := crossoverStandardizedDriverHybridComponent K s (k + 1) p i a
    let β := crossoverFrameShearOrientationSign a d
    crossoverComplexRealPart d f = β * (s * crossoverUnrestrictedShearComponents z (b, d) i) ∧
    crossoverComplexRealPart d (g - f) = -β * crossoverCoupledShearSiteCorrection K y.2 y.1 s z i (b, d) := by
  intro S y z f g β
  let w := ginibreFrameCoupledFreeRow K ((y.2, y.1), z)
  obtain ⟨hf, hg⟩ := crossoverFrameDriverShearHybrid_current_components K p i b a ha
  constructor
  · unfold f crossoverStandardizedDriverHybridComponent
    rw [hf, crossoverComplexRealPart_real_mul, crossoverComplexRealPart_orientation,
      crossoverFreeShearComponent_realPart]
    unfold β
    ring
  · unfold f g crossoverStandardizedDriverHybridComponent
    rw [hg, hf, crossoverComplexRealPart_sub, crossoverComplexRealPart_real_mul,
      crossoverComplexRealPart_real_mul, crossoverComplexRealPart_orientation,
      crossoverComplexRealPart_orientation]
    have h := crossoverScaledShearRealPart_sub_eq_siteCorrection K y.2 y.1 s z i b d
    change s * (crossoverComplexRealPart d (crossoverUnrestrictedShear z i b) -
      crossoverComplexRealPart d (ginibreFrameClosedShearRow y.2 y.1 w (i, b))) =
      crossoverCoupledShearSiteCorrection K y.2 y.1 s z i (b, d) at h
    rw [← h]
    unfold β
    ring

theorem crossoverStandardizedDriverHybridComponent_outside_readout {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ)
    (p : P[n,k+1+m]) (i : Fin (n + 1)) (a : GinibreHermitianComponent (k + 1 + m)) (d : Fin 2)
    (ha : crossoverFrameComplexComponentShearRow a ≠ some (⟨k, by omega⟩ : Fin (k + 1 + m))) :
    let f := crossoverStandardizedDriverHybridComponent K s k p i a
    let g := crossoverStandardizedDriverHybridComponent K s (k + 1) p i a
    g = f ∧
      crossoverComplexRealPart d f =
        crossoverOutsideShearCoordinate K s i a d ((crossoverFrameCurrentShearSplit n k m) p).1 := by
  intro f g
  let row : Fin (k + 1 + m) := ⟨k, by omega⟩
  let x := crossoverHierarchicalFrameDriverReadout K (k + 1 + m) p
  constructor
  · have h := crossoverFrameComplexComponent_shearHybrid_succ row (ginibreFrameCloseCoordinates x.1 i) (x.2 i) a
    rw [ite_eq_right ha] at h
    exact congrArg (fun z : ℂ ↦ (s : ℂ) * z) h
  · unfold f crossoverStandardizedDriverHybridComponent
    rw [crossoverComplexRealPart_real_mul]
    exact crossoverFrameDriverShearHybrid_outside_realPart K s p i a d ha

end NHBandPoisson
