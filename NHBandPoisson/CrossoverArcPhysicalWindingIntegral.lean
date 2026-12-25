module

public import NHBandPoisson.CrossoverArcPhysicalOrdinaryIntegral
public import NHBandPoisson.CrossoverArcSpatialWindingIntegral
public import NHBandPoisson.CrossoverArcPhysicalCompanionDensity

/-! The actual spatial companion moment at each Haar pin is an exact
signed winding integral with site-dependent one-dimensional ordinary weights. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "M" => Matrix F F ℂ
local notation "Pin" => Fin 1⊕Fin m
local notation "I" => J×F

def crossoverArcPhysicalSignedWindingMoment (k : ℕ) (b : J→ℝ)
    (a g : J→ℂ) (w : ℂ) : ℂ :=
  ((2*Real.pi)⁻¹)^l*∑ j∈crossoverRankOneAdmissibleWindings (l+1),
    ∫ x in crossoverRankOneOpenWindingChart j,
      crossoverArcCompanionRadialJacobian b*
        ∫ r,crossoverArcCenteredCompanionRadialIntegrand k b
          (crossoverRankOneRealWindingArray j x) a g w r
          ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))

set_option maxHeartbeats 5700000 in
theorem integral_crossoverArcPhysicalCompanionFactor_eq_signedWindingMoment (hSize : 3≤l+1)
    (d : Pin≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (g a : J→ℂ) (w : ℂ) (u : ComplexUnitary Pin) (hg : ∃ i,g i≠0)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) i).det≠0) :
    let W := ((1+k:ℕ):ℝ≥0)
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1)
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let b := crossoverRankOneSchurLogIncrements d u
    (∫ R : J→M,∫ Y : J→ComplexUnitary F,crossoverArcPhysicalCompanionFactor b a g w R Y k ∂μ ∂ν)=
      crossoverArcPhysicalSignedWindingMoment k b a g w := by
  intro W ν μ b
  obtain ⟨Q,Q₀,L,U,B,hWeighted,hL,hU,hB,_⟩ :=
    exists_crossoverArcSpatialBorderSquaredMoment_eq_ringIntegral d q g u hg hMass hu
  have hQ := crossoverRankOneSchurAmplitude_eq_heights d u hMass Q B hB
  rw [hQ] at hWeighted hU
  let c := (Real.sqrt (∑ i : J,‖g i‖^2*crossoverRankOneSchurBlockMass d u i):ℂ)
  let Q' := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
  let E (i : J) := Lᴴ*ginibreRingAmplitudeBlock i*L
  let C (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q' U
  let z (i : J) := a i+w*g i
  let D := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
    Q' L U (fun i ↦ crossoverRankOneScalarMatrix (a i)) (Matrix.diagonal (fun i : I ↦ z i.1))
  let F₀ := crossoverArcSpatialPolarFactor D (fun _ : F ↦ 0) (fun i _ ↦ z i) E C ginibreRingOrdinaryWeight k
  have hF (R : J→M) (Y : J→ComplexUnitary F) :
      crossoverArcPhysicalCompanionFactor b a g w R Y k=(‖c‖^2:ℂ)*F₀ R Y := by
    have h := det_ginibreFormalSpatialRankOneSpecial_eq_modeBorder hSize b Q₀ L U a g w c R Y
      hL hU hWeighted
    unfold F₀ crossoverArcSpatialPolarFactor ginibreFormalSpatialFactoredDeterminant crossoverArcPhysicalCompanionFactor
    rw [← mul_assoc]
    congr 1
    simpa only [Complex.real_smul,Complex.ofReal_pow,crossoverArcPhysicalCompanionSpecial,D,E,C,Q',z]
      using h.symm
  let Y (j : ℤ) (x : Fin l→ℝ) := crossoverRankOneAngularFrame (crossoverRankOneRealWindingArray j x)
  have hW : 0<W := by unfold W; positivity
  calc
    _=(‖c‖^2:ℂ)*(∫ R : J→M,∫ Y : J→ComplexUnitary F,F₀ R Y ∂μ ∂ν) := by
      simp_rw [hF,integral_const_mul]
    _=(‖c‖^2:ℂ)*(((2*Real.pi)⁻¹)^l*∑ j∈crossoverRankOneAdmissibleWindings (l+1),
        ∫ x in crossoverRankOneOpenWindingChart j,∫ R : J→M,F₀ R (Y j x) ∂ν) :=
      congrArg ((‖c‖^2:ℂ)*·) (integral_crossoverArcSpatialPolarFactor_eq_windings
        D _ _ E C ginibreRingOrdinaryWeight k hW)
    _=((2*Real.pi)⁻¹)^l*∑ j∈crossoverRankOneAdmissibleWindings (l+1),
        ∫ x in crossoverRankOneOpenWindingChart j,
          ∫ R : J→M,crossoverArcPhysicalCompanionFactor b a g w R (Y j x) k ∂ν := by
      rw [mul_left_comm,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [hF,integral_const_mul]
    _=_ := by
      unfold crossoverArcPhysicalSignedWindingMoment
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      exact integral_crossoverArcPhysicalCompanionFactor_angularFrame_eq_radial hSize k b
        (crossoverRankOneRealWindingArray j x) (sum_logMassIncrements _) j
        (sum_crossoverRankOneRealWindingArray j x) a g w

set_option maxHeartbeats 4500000 in
theorem crossoverRingArcSpatialCompanionDensity_eq_signedWindingMoment {n : ℕ} (hSize : 3≤l+1)
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (hA : A.Nonempty) (a : J→ℂ) (ε z w : ℂ) (b : ℂ→ℂ) :
    let d := schurFlagRingLayout h hm
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    let β (i : J) := crossoverRingArcSpatialSite (k:=k) A a ε z (i,0)
    let g (i : J) := if i∈A then (1:ℂ) else 0
    crossoverRingArcSpatialCompanionDensity h hm A a ε z w b=
      ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
      ∫⁻ u : ComplexUnitary Pin,
        (crossoverRankOnePinConstraint d q 0 u*
          ENNReal.ofReal (Real.exp (-crossoverArcSpatialBlockPinAction (1+k) β (crossoverRankOneSchurBlockMass d u))))*
        (ENNReal.ofReal (‖Complex.exp (-w*conj (b z))‖^2)*
          ENNReal.ofReal (crossoverArcPhysicalSignedWindingMoment k (crossoverRankOneSchurLogIncrements d u)
            β g (ε*w)).re) ∂complexUnitaryHaar Pin := by
  intro d q β g
  rw [crossoverRingArcSpatialCompanionDensity_eq_physicalRingIntegral hSize h hm A hA a ε z w b]
  apply congrArg (fun s : ℝ≥0∞ ↦ ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal
    (schurFlagReferenceVolumeFactor (1+m) 1)*s)
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ q),
    ae_schurFlagRingBlockMass_posDef d (by omega : 0<1+k) (by omega : 1≤1+k)] with u hu hMass
  have hg : ∃ i,g i≠0 := by
    obtain ⟨i,hi⟩ := hA
    exact ⟨i,by simp [g,hi]⟩
  have hWind := integral_crossoverArcPhysicalCompanionFactor_eq_signedWindingMoment hSize d q g β (ε*w)
    u hg hMass hu
  dsimp only at hWind ⊢
  rw [hWind]

end NHBandPoisson
