module

public import NHBandPoisson.CrossoverArcPhysicalWindingMeasurable
public import NHBandPoisson.CrossoverRankOneSchurPinnedIntegral

/-! The actual arc companion density is an exact pinned positive-increment
integral of its signed angular and ordinary factors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin l→ℝ
local notation "Pin" => Fin 1⊕Fin m

def crossoverArcPhysicalMassShares (b : J→ℝ) : J→ℝ :=
  normalizeCoordinateWeights (fun i ↦ Real.exp (cyclicPrefixValues b i))

theorem measurable_crossoverArcPhysicalMassShares :
    Measurable (crossoverArcPhysicalMassShares (l:=l)) := by
  unfold crossoverArcPhysicalMassShares
  apply (measurable_normalizeCoordinateWeights _).comp
  apply measurable_pi_iff.mpr
  intro i
  simp only [cyclicPrefixValues_eq_sum_prefixBonds]
  fun_prop

private theorem arc_massShares_pinned (x : X) :
    crossoverArcPhysicalMassShares (pinnedIncrementEquiv l x).val=
      normalizeCoordinateWeights (pinnedProfileMass x) := by
  unfold crossoverArcPhysicalMassShares
  congr 1
  funext i
  rw [pinnedProfileMass_eq_exp]
  congr 1
  have h := ringLogMassDiff_pinnedIncrementEquiv x i (0:J)
  rw [ringLogMassDiff] at h
  simpa [cyclicPrefixValues_eq_sum_prefixBonds,prefixBonds,pinnedRealProfile] using h

def crossoverArcFreeCompanionIntegrand (k : ℕ) (a g : J→ℂ) (w gauge : ℂ) (x : X) : ℝ≥0∞ :=
  let b := crossoverRankOneFreeArray x
  let s := crossoverArcPhysicalMassShares b
  ENNReal.ofReal (Real.exp (-(k+1:ℝ)*periodicEnergy 0 b))*
    ENNReal.ofReal (Real.exp (-crossoverArcSpatialBlockPinAction (1+k) a s))*
      (ENNReal.ofReal (‖Complex.exp gauge‖^2)*
        ENNReal.ofReal (crossoverArcPhysicalSignedWindingMoment k b a g w).re)

private theorem measurable_arcBlockPinAction (k : ℕ) (a : J→ℂ) :
    Measurable (crossoverArcSpatialBlockPinAction (1+k) a) := by
  unfold crossoverArcSpatialBlockPinAction crossoverRankOneAverageMass
  fun_prop

private theorem measurable_arcFreeCompanionIntegrand (hL : 3≤l+1) (k : ℕ)
    (a g : J→ℂ) (w gauge : ℂ) : Measurable (crossoverArcFreeCompanionIntegrand k a g w gauge) := by
  let b := crossoverRankOneFreeArray (l:=l)
  let s := crossoverArcPhysicalMassShares ∘ b
  have hb : Measurable b := continuous_crossoverRankOneFreeArray.measurable
  have hs : Measurable s := measurable_crossoverArcPhysicalMassShares.comp hb
  have hAction : Measurable (fun b : J→ℝ ↦ periodicEnergy 0 b) := by
    unfold periodicEnergy localEnergy ratioEnergy neighborhoodRatio
    fun_prop
  have hE : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-(k+1:ℝ)*periodicEnergy 0 (b x)))) :=
    ENNReal.measurable_ofReal.comp (((hAction.comp hb).const_mul _).exp)
  have hP : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-crossoverArcSpatialBlockPinAction (1+k) a (s x)))) :=
    ENNReal.measurable_ofReal.comp ((((measurable_arcBlockPinAction k a).comp hs).neg).exp)
  have hF : Measurable (fun x ↦ ENNReal.ofReal (crossoverArcPhysicalSignedWindingMoment k (b x) a g w).re) :=
    ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.comp
      ((measurable_crossoverArcPhysicalSignedWindingMoment hL k a g w).comp hb))
  exact (hE.mul hP).mul (hF.const_mul _)

/-- Recover the free logarithmic increments from the normalized block masses. -/
def crossoverArcLogFreeReadout (s : J→ℝ) : X :=
  fun i ↦ logMassIncrements (Real.log ∘ s) i.castSucc

/-- The spatial companion density with an additional test of the
free logarithmic increments of the pinned right line. -/
def crossoverRingArcSpatialCompanionDensityPathTest
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) (ε z w : ℂ) (b : ℂ→ℂ) (ψ : X→ℝ≥0∞) : ℝ≥0∞ :=
  let d := schurFlagRingLayout h hm
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let β := crossoverRingArcSpatialSite A a ε z ∘ d
  let B (i : Pin) := β i+(ε*w)*(if (d i).1∈A then 1 else 0)
  let V (u : ComplexUnitary Pin) (i : Pin) := (if (d i).1∈A then 1 else 0)*u.val i (Sum.inl 0)
  ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ u : ComplexUnitary Pin,ψ (crossoverArcLogFreeReadout (crossoverRankOneSchurBlockMass d u))*
      (crossoverArcSchurSpatialPinDensity d q γ β u*
        (ENNReal.ofReal (‖Complex.exp (-w*conj (b z))‖^2)*
          crossoverArcSpatialBorderSquaredMoment d q γ β B u (V u)))
    ∂complexUnitaryHaar Pin

def crossoverArcSpatialCompanionDensityMarkedPathTest
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (β g : J→ℂ) (ε w gauge : ℂ) (ψ : X→ℝ≥0∞) : ℝ≥0∞ :=
  let d := schurFlagRingLayout h hm
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let a (i : Pin) := β (d i).1
  let B (i : Pin) := a i+(ε*w)*g (d i).1
  let V (u : ComplexUnitary Pin) (i : Pin) := g (d i).1*u.val i (Sum.inl 0)
  ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ u : ComplexUnitary Pin,ψ (crossoverArcLogFreeReadout (crossoverRankOneSchurBlockMass d u))*
      (crossoverArcSchurSpatialPinDensity d q γ a u*
        (ENNReal.ofReal (‖Complex.exp gauge‖^2)*
          crossoverArcSpatialBorderSquaredMoment d q γ a B u (V u)))
    ∂complexUnitaryHaar Pin


set_option maxHeartbeats 7800000 in
theorem crossoverArcSpatialCompanionDensityMarkedPathTest_eq_freePinnedIntegral
    (hSize : 3≤l+1) (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (β g : J→ℂ) (hg : ∃ i,g i≠0) (ε w gauge : ℂ)
    (ψ : X→ℝ≥0∞) (hψ : Measurable ψ) :
    ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
      crossoverRankOneSchurConstraintConstant k l 0*
      (∫⁻ x : X,ψ x*crossoverArcFreeCompanionIntegrand k β g (ε*w) gauge x)=
      crossoverArcSpatialCompanionDensityMarkedPathTest h hm β g ε w gauge ψ := by
  let d := schurFlagRingLayout h hm
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let T := normalizeCoordinateWeights (W:=l+1) ∘ pinnedProfileMass (k:=l)
  let f := ringFreeIncrements ∘ pinnedIncrementEquiv l
  let U (x : X) := ψ x*crossoverArcFreeCompanionIntegrand k β g (ε*w) gauge x
  let F (s : J→ℝ) :=
    ψ (crossoverArcLogFreeReadout s)*((crossoverRankOneConstraintDensity k 0 s*
      ENNReal.ofReal (Real.exp (-crossoverArcSpatialBlockPinAction (1+k) β s)))*
      (ENNReal.ofReal (‖Complex.exp gauge‖^2)*
        ENNReal.ofReal (crossoverArcPhysicalSignedWindingMoment k (logMassIncrements (Real.log ∘ s))
          β g (ε*w)).re))
  have hT : Measurable T := (measurable_normalizeCoordinateWeights _).comp continuous_pinnedProfileMass.measurable
  have hb : Measurable (fun s : J→ℝ ↦ logMassIncrements (Real.log ∘ s)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (Real.measurable_log.comp (measurable_pi_apply _)).sub
      (Real.measurable_log.comp (measurable_pi_apply i))
  have hF : Measurable F := by
    have hP := ENNReal.measurable_ofReal.comp (((measurable_arcBlockPinAction k β).neg).exp)
    have hW := ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.comp
      ((measurable_crossoverArcPhysicalSignedWindingMoment hSize k β g (ε*w)).comp hb))
    have hRead : Measurable (crossoverArcLogFreeReadout (l:=l)) :=
      measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply i.castSucc).comp hb)
    exact (hψ.comp hRead).mul (((measurable_crossoverRankOneConstraintDensity k l 0).mul hP).mul (hW.const_mul _))
  have hU : Measurable U := hψ.mul (measurable_arcFreeCompanionIntegrand hSize k β g (ε*w) gauge)
  have hp : (∫⁻ u : ComplexUnitary Pin,
        ψ (crossoverArcLogFreeReadout (crossoverRankOneSchurBlockMass d u))*
        ((crossoverRankOnePinConstraint d q 0 u*
          ENNReal.ofReal (Real.exp (-crossoverArcSpatialBlockPinAction (1+k) β (crossoverRankOneSchurBlockMass d u))))*
        (ENNReal.ofReal (‖Complex.exp gauge‖^2)*
          ENNReal.ofReal (crossoverArcPhysicalSignedWindingMoment k (crossoverRankOneSchurLogIncrements d u)
            β g (ε*w)).re)) ∂complexUnitaryHaar Pin)=
      ∫⁻ u : ComplexUnitary Pin,F (crossoverRankOneSchurBlockMass d u) ∂complexUnitaryHaar Pin := by
    apply lintegral_congr_ae
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ q),
      ae_schurFlagRingBlockMass_posDef d (by omega : 0<1+k) (by omega : 1≤1+k)] with u hu hs
    have hC := schurFlagRowConstraintDensity_rankOne_eq hSize d q u hs hu 0
    unfold crossoverRankOnePinConstraint
    rw [schurFlagUpperOfSpectral_rankOne,show (0:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ)=
      crossoverRankOneScalarMatrix 0 from rfl,hC]
    rfl
  have hWeight (x : X) : pinnedGammaProfileDensity k l x*F (T x)=
      crossoverRankOneSchurConstraintConstant k l 0*U (f x) := by
    have hNorm := logMassIncrements_normalized_pinnedProfileMass x
    have hFree := crossoverRankOneFreeArray_ringFreeIncrements (pinnedIncrementEquiv l x)
    have hS : crossoverArcPhysicalMassShares (crossoverRankOneFreeArray (f x))=T x := by
      change crossoverArcPhysicalMassShares (crossoverRankOneFreeArray
        (ringFreeIncrements (pinnedIncrementEquiv l x)))=T x
      rw [hFree,arc_massShares_pinned]
      rfl
    have hW : pinnedGammaProfileDensity k l x*crossoverRankOneConstraintDensity k 0 (T x)=
      crossoverRankOneSchurConstraintConstant k l 0*
        ENNReal.ofReal (Real.exp (-(k+1:ℝ)*periodicEnergy 0 (pinnedIncrementEquiv l x).val)) := by
      simpa only [T,Function.comp_apply,crossoverRankOneSchurConstraintConstant,norm_zero,
        zero_pow (by decide : (2:ℕ)≠0)] using
        pinnedGammaProfileDensity_mul_crossoverRankOneConstraintDensity k (0:ℂ) x
    unfold F U crossoverArcFreeCompanionIntegrand
    dsimp only
    rw [hS]
    have hN : logMassIncrements (Real.log ∘ T x)=(pinnedIncrementEquiv l x).val := hNorm
    have hRead : crossoverArcLogFreeReadout (T x)=f x := by
      unfold crossoverArcLogFreeReadout
      rw [hN]
      rfl
    rw [hN,hRead,show crossoverRankOneFreeArray (f x)=(pinnedIncrementEquiv l x).val from hFree]
    calc
      _=(pinnedGammaProfileDensity k l x*crossoverRankOneConstraintDensity k 0 (T x))*
          (ψ (f x)*ENNReal.ofReal (Real.exp (-crossoverArcSpatialBlockPinAction (1+k) β (T x)))*
            (ENNReal.ofReal (‖Complex.exp gauge‖^2)*
              ENNReal.ofReal (crossoverArcPhysicalSignedWindingMoment k (pinnedIncrementEquiv l x).val β g (ε*w)).re)) := by ac_rfl
      _=_ := by rw [hW]; ac_rfl
  have hWind : crossoverArcSpatialCompanionDensityMarkedPathTest h hm β g ε w gauge ψ=
      ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
        ∫⁻ u : ComplexUnitary Pin,
          ψ (crossoverArcLogFreeReadout (crossoverRankOneSchurBlockMass d u))*
          ((crossoverRankOnePinConstraint d q 0 u*
            ENNReal.ofReal (Real.exp (-crossoverArcSpatialBlockPinAction (1+k) β (crossoverRankOneSchurBlockMass d u))))*
            (ENNReal.ofReal (‖Complex.exp gauge‖^2)*
              ENNReal.ofReal (crossoverArcPhysicalSignedWindingMoment k (crossoverRankOneSchurLogIncrements d u)
                β g (ε*w)).re)) ∂complexUnitaryHaar Pin := by
    unfold crossoverArcSpatialCompanionDensityMarkedPathTest
    apply congrArg (fun s : ℝ≥0∞ ↦ ENNReal.ofReal (‖ε‖^2)*
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*s)
    apply lintegral_congr_ae
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ q),
      ae_schurFlagRingBlockMass_posDef d (by omega : 0<1+k) (by omega : 1≤1+k)] with u hu hMass
    have hB := crossoverArcSpatialBorderSquaredMoment_eq_physicalRingIntegral hSize d q g β (ε*w) u hg hMass hu
    have hW := integral_crossoverArcPhysicalCompanionFactor_eq_signedWindingMoment hSize d q g β
      (ε*w) u hg hMass hu
    have hPin := crossoverArcSchurSpatialPinDensity_eq_center_mul_blockExp d q hSize β u hMass hu
    let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    change ψ (crossoverArcLogFreeReadout (crossoverRankOneSchurBlockMass d u)) *
      (crossoverArcSchurSpatialPinDensity d q γ (fun i ↦ β (d i).1) u *
        (ENNReal.ofReal (‖Complex.exp gauge‖^2) *
          crossoverArcSpatialBorderSquaredMoment d q γ (fun i ↦ β (d i).1)
            (fun i ↦ β (d i).1+(ε*w)*g (d i).1) u (crossoverArcWeightedPinColumn d g u))) = _
    rw [hPin,hB,hW]
  rw [hWind]
  change _=ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*_
  rw [hp,← lintegral_map hF (measurable_crossoverRankOneSchurBlockMass d),
    map_crossoverRankOneSchurBlockMass_eq_pinned d,lintegral_map hF hT]
  change _=ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ x,(F ∘ T) x ∂(volume : Measure X).withDensity (pinnedGammaProfileDensity k l)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_pinnedGammaProfileDensity k l) (hF.comp hT)]
  change _=ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ x,pinnedGammaProfileDensity k l x*F (T x)
  simp_rw [hWeight]
  have hf : MeasurePreserving f volume volume := measurePreserving_ringFreeIncrements_pinned l
  change _=ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ x,crossoverRankOneSchurConstraintConstant k l 0*(U ∘ f) x
  rw [lintegral_const_mul _ (hU.comp hf.measurable)]
  have hI : (∫⁻ x,(U ∘ f) x)=∫⁻ x,U x := by
    change (∫⁻ x,U (f x))=_
    rw [← lintegral_map hU hf.measurable,hf.map_eq]
  rw [hI]
  unfold U
  ac_rfl


theorem crossoverRingArcSpatialCompanionDensityPathTest_eq_freePinnedIntegral
    (hSize : 3≤l+1) (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (hA : A.Nonempty) (a : J→ℂ) (ε z w : ℂ) (b : ℂ→ℂ)
    (ψ : X→ℝ≥0∞) (hψ : Measurable ψ) :
    let β (i : J) := crossoverRingArcSpatialSite (k:=k) A a ε z (i,0)
    let g (i : J) := if i∈A then (1:ℂ) else 0
    ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
      crossoverRankOneSchurConstraintConstant k l 0*
      (∫⁻ x : X,ψ x*crossoverArcFreeCompanionIntegrand k β g (ε*w) (-w*conj (b z)) x)=
      crossoverRingArcSpatialCompanionDensityPathTest h hm A a ε z w b ψ := by
  intro β g
  have hg : ∃ i,g i≠0 := by
    obtain ⟨i,hi⟩ := hA
    exact ⟨i,by simp [g,hi]⟩
  exact crossoverArcSpatialCompanionDensityMarkedPathTest_eq_freePinnedIntegral hSize h hm
    β g hg ε w (-w*conj (b z)) ψ hψ

set_option maxHeartbeats 6800000 in
theorem crossoverRingArcSpatialCompanionDensity_eq_freePinnedIntegral
    (hSize : 3≤l+1) (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (hA : A.Nonempty) (a : J→ℂ) (ε z w : ℂ) (b : ℂ→ℂ) :
    let β (i : J) := crossoverRingArcSpatialSite (k:=k) A a ε z (i,0)
    let g (i : J) := if i∈A then (1:ℂ) else 0
    ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
      crossoverRankOneSchurConstraintConstant k l 0*
      (∫⁻ x : X,crossoverArcFreeCompanionIntegrand k β g (ε*w) (-w*conj (b z)) x)=
      crossoverRingArcSpatialCompanionDensity h hm A a ε z w b := by
  simpa only [crossoverRingArcSpatialCompanionDensityPathTest,crossoverRingArcSpatialCompanionDensity,
    one_mul] using
    crossoverRingArcSpatialCompanionDensityPathTest_eq_freePinnedIntegral hSize h hm A hA a ε z w b
      (fun _ ↦ 1) measurable_const

end NHBandPoisson
