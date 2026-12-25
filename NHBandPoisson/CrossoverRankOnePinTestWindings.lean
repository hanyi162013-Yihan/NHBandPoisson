module

public import NHBandPoisson.CrossoverRankOnePinTestIntensity
public import NHBandPoisson.CrossoverRankOneSchurDetMoment

/-! On a regular Haar frame the two-source complement moment equals
the finite sum of the mixed radial integrals over winding sectors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder NNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "X" => Fin 1 × Fin 1
local notation "K" => X × Fin l
local notation "A" => K ⊕ X

set_option maxHeartbeats 2100000 in
theorem coe_toReal_crossoverRankOnePinTestDetMoment_eq_mixedWindings (hL : 3≤l+1)
    (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det≠0)
    (a z : ℂ) :
    let b := crossoverRankOneSchurLogIncrements d u
    ∃ Q₀ : Matrix A K ℂ,
      Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ ∧
      ((crossoverRankOnePinTestDetMoment d q a z u).toReal:ℂ) =
        ((2*Real.pi)⁻¹)^l*∑ r ∈ crossoverRankOneAdmissibleWindings (l+1),
          ∫ x in crossoverRankOneOpenWindingChart r,
            let y := crossoverRankOneRealWindingArray r x
            ∫ p : J→ℝ, (∏ i,
                (((‖z‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor
                  (y ((finRotate (l+1)).symm i)) (y i)*(p i:ℂ))^k)*
              crossoverRankOneMixedSiteDeterminant b y a z Q₀ (fun i ↦ (p i:ℂ))
                ∂Measure.pi (fun _ ↦ expMeasure (k+1:ℝ)) := by
  intro b
  obtain ⟨V,U₀,B,hFrame,hB,hRadial⟩ := integral_crossoverRankOneMixedSchurDet_eq_redistributed d q u hMass hV
  obtain ⟨hU₀,hP⟩ := crossoverRankOneSchurFromCols_grams V U₀ hFrame
  have hAmplitude := crossoverRankOneSchurAmplitude_eq_heights d u hMass V B hB
  have hInt := hRadial a z
  rw [hAmplitude] at hP hInt
  have hB0 := toReal_crossoverRankOnePinTestDetMoment_eq_integral d q a z u hV
  simp only [schurFlagUpperOfSpectral_rankOne] at hB0
  obtain ⟨Q₀,hQ₀,hWind⟩ := integral_crossoverRankOneMixedSchurRadialAngular_eq_windings hL b
    (sum_logMassIncrements _) U₀ hU₀ hP k a z
  refine ⟨Q₀,hQ₀,?_⟩
  rw [hB0,← integral_complex_ofReal]
  exact hInt.trans hWind

end NHBandPoisson
