module

public import NHBandPoisson.CrossoverRankOneReducedPalmCount

/-! The finite pair coarea in terms of the one-point intensity and
the probability law of the complementary spectrum. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)
local notation "B" => BandEigenvalueIndex (1+k) (l+1)
local notation "U" => ComplexUnitary R

set_option maxHeartbeats 1300000 in
theorem crossoverRankOnePinTestIntensity_mul_lintegral_ComplementPalm_eq
    (d : R≃I) (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (g : U×SchurFlagSplitRows (schurFlagReindexedRingSupport d) q→ℝ≥0∞)
    (hg : Measurable g) (h0 : crossoverRankOnePinTestIntensity d q a a≠0)
    (hTop : crossoverRankOnePinTestIntensity d q a a≠⊤) :
    let S := schurFlagReindexedRingSupport d
    let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    crossoverRankOnePinTestIntensity d q a a *
      (∫⁻ p,g p ∂crossoverRankOneComplementPalmMeasure d q a)=
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        ∫⁻ u : U,crossoverRankOnePinConstraint d q a u *
          ∫⁻ y,ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,y)‖^2)*g (u,y)
            ∂schurFlagRegressionSampleLaw S q σ
          ∂complexUnitaryHaar R := by
  intro S σ
  let X := U × SchurFlagSplitRows S q
  let D (p : X) := ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a p‖^2)
  have hD : Measurable D :=
    ((measurable_crossoverRankOnePinnedDet d q a a).norm.pow_const (2:ℕ)).ennreal_ofReal
  unfold crossoverRankOneComplementPalmMeasure
  rw [lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel h0 hTop,one_mul]
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hg,lintegral_crossoverRankOneHaarPinMeasure_eq d q a (hD.mul hg)]
  rfl

/-- An off-diagonal pair test is integrated by a reduced Palm probability
at pins where the one-point intensity is positive and finite. -/
theorem lintegral_crossoverRankOneReducedPalmCount_eq_intensity
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (g : ℂ × ℂ→ℝ≥0∞) (hg : Measurable g) (hDiag : ∀ a, g (a,a)=0) :
    let d := schurFlagRingLayout h hm
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    (∀ a : ℂ, (crossoverRankOnePinTestIntensity d q a a≠0 ∧
       crossoverRankOnePinTestIntensity d q a a≠⊤) ∨ (∀ z, g (a,z)=0)) →
    (∫⁻ A : M,∑ i : B,∑ j : B,g (orderedEigenvalues A i,orderedEigenvalues A j)
      ∂matrixLaw (1+k) (l+1)) =
      ∫⁻ a : ℂ,crossoverRankOnePinTestIntensity d q a a *
        ∫⁻ p,∑ j : Fin (Fintype.card (Fin m)),
          g (a,orderedEigenvalues (crossoverRankOnePinnedComplement d q a p) j)
          ∂crossoverRankOneComplementPalmMeasure d q a := by
  intro d q hs
  let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)
  let S := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let G (a : ℂ) (p : U×SchurFlagSplitRows S q) :=
    ∑ j : Fin (Fintype.card (Fin m)),g (a,orderedEigenvalues (crossoverRankOnePinnedComplement d q a p) j)
  have hG (a : ℂ) : Measurable (G a) := Finset.measurable_fun_sum _ fun j _ ↦ hg.comp
    (measurable_const.prodMk ((measurable_orderedEigenvalues.eval (a:=j)).comp
      (measurable_crossoverRankOnePinnedComplement d q a)))
  refine (lintegral_crossoverRankOneReducedPalmCount h hm g hg hDiag).trans ?_
  calc
    _ = ∫⁻ a : ℂ,c * (∫⁻ u : U,crossoverRankOnePinConstraint d q a u *
        ∫⁻ y,ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,y)‖^2)*G a (u,y)
          ∂schurFlagRegressionSampleLaw S q σ ∂complexUnitaryHaar R) :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = _ := by
      apply lintegral_congr
      intro a
      rcases hs a with ⟨h0,hTop⟩ | hZ
      · exact (crossoverRankOnePinTestIntensity_mul_lintegral_ComplementPalm_eq d q a
          (G a) (hG a) h0 hTop).symm
      · simp [G,hZ]

end NHBandPoisson
