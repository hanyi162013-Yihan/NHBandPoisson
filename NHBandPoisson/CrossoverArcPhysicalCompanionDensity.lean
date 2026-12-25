module

public import NHBandPoisson.CrossoverArcPhysicalRingMoment
public import NHBandPoisson.CrossoverArcSpatialBlockPin
public import NHBandPoisson.SchurFlagHaarBlockRank

/-! The actual tilted arc companion density is a Haar integral of the
explicit physical determinant, centered pin density, and spatial tilt. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "R" => Fin 1⊕Fin m

set_option maxHeartbeats 5000000 in
theorem crossoverRingArcSpatialCompanionDensity_eq_physicalRingIntegral (hSize : 3≤l+1)
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (hA : A.Nonempty) (a : J→ℂ) (ε z w : ℂ) (b : ℂ→ℂ) :
    let d := schurFlagRingLayout h hm
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    let W := ((1+k:ℕ):ℝ≥0)
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1)
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let β (i : J) := crossoverRingArcSpatialSite (k:=k) A a ε z (i,0)
    let g (i : J) := if i∈A then (1:ℂ) else 0
    crossoverRingArcSpatialCompanionDensity h hm A a ε z w b=
      ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
      ∫⁻ u : ComplexUnitary R,
        (crossoverRankOnePinConstraint d q 0 u*
          ENNReal.ofReal (Real.exp (-crossoverArcSpatialBlockPinAction (1+k) β (crossoverRankOneSchurBlockMass d u))))*
        (ENNReal.ofReal (‖Complex.exp (-w*conj (b z))‖^2)*
          ENNReal.ofReal ((∫ X : J→Matrix F F ℂ,∫ Y : J→ComplexUnitary F,
            crossoverArcPhysicalCompanionFactor (crossoverRankOneSchurLogIncrements d u) β g (ε*w) X Y k ∂μ ∂ν).re))
        ∂complexUnitaryHaar R := by
  intro d q W ν μ β g
  unfold crossoverRingArcSpatialCompanionDensity
  apply congrArg (fun s : ℝ≥0∞ ↦ ENNReal.ofReal (‖ε‖^2)*
    ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*s)
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding (schurFlagReindexedRingSupport d) q),
    ae_schurFlagRingBlockMass_posDef d (by omega : 0<1+k) (by omega : 1≤1+k)] with u hu hMass
  have hg : ∃ i,g i≠0 := by
    obtain ⟨i,hi⟩ := hA
    exact ⟨i,by simp [g,hi]⟩
  change crossoverArcSchurSpatialPinDensity d q (6*W)⁻¹ (fun i ↦ β (d i).1) u*
    (ENNReal.ofReal (‖Complex.exp (-w*conj (b z))‖^2)*
      crossoverArcSpatialBorderSquaredMoment d q (6*W)⁻¹ (fun i ↦ β (d i).1)
        (fun i ↦ β (d i).1+(ε*w)*g (d i).1) u (crossoverArcWeightedPinColumn d g u))=_
  rw [crossoverArcSchurSpatialPinDensity_eq_center_mul_blockExp d q hSize β u hMass hu,
    crossoverArcSpatialBorderSquaredMoment_eq_physicalRingIntegral hSize d q g β (ε*w) u hg hMass hu]

end NHBandPoisson
