module

public import NHBandPoisson.GinibrePhysicalGramSimplexAlignment
public import NHBandPoisson.GinibreRetainedSchurSourceError

/-! The source weight in the signed tangent integral agrees with the
physical Schur weight used in the radial approximation. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 3400000 in
theorem ginibreSchurMassCost_eq_physicalSchurCost (hL : 3≤l+1) (x : X) (A : M) :
    ginibreSchurMassCost
        (ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))) A=
      ginibreRingPhysicalSchurCost x A := by
  rw [← ginibreFramePhysicalAmplitude_gram_eq_normalizedCone x,
    ginibreRingPhysicalSchurCost_eq_flagMeanCost hL x A]
  simp only [ginibreSchurMassCost,ginibreFlagMeanCost,flagConstraintCovariance,
    ginibreRingAmplitudeBlock_crossGram,ginibreRingAmplitudeActive_crossGram hL,
    frameMassThreePointAverage]

set_option maxHeartbeats 4200000 in
theorem ginibreSchurMassShiftedWeight_eq_physicalSchurTriangularWeight
    (hL : 3≤l+1) (x : X) (a : ℂ) (z : F→ℂ) (W : ℝ)
    (t : FlagLowerEntry (k+1)→ℂ) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let T := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
    Real.exp (-W*(ginibreSchurMassCost B (schurFlagUpperOfSpectral z t)-
      ‖a‖^2*ginibreSchurMassCost B (1:M))) =
    Real.exp (-W*(2*((((l+1:ℕ):ℂ))*a*star T.trace).re)) *
      ginibreRingPhysicalSchurTriangularWeight x a z W t := by
  intro B T
  have hSrc : schurFlagUpperOfSpectral z t=a • (1:M)+T := by
    ext i j
    change schurFlagUpperOfSpectral z t i j=(a • (1:M)+T) i j
    by_cases h : i=j
    · subst j
      simp [T,schurFlagUpperOfSpectral]
      ring
    · simp [T,schurFlagUpperOfSpectral,h]
  have hCost (A : M) : ginibreSchurMassCost B A=ginibreRingPhysicalSchurCost x A :=
    ginibreSchurMassCost_eq_physicalSchurCost hL x A
  rw [hSrc,hCost,hCost]
  unfold ginibreRingPhysicalSchurTriangularWeight ginibreRingPhysicalSchurMixedError
  rw [← Real.exp_add]
  change _=Real.exp _
  congr 1
  ring

end NHBandPoisson
