module

public import NHBandPoisson.CrossoverArcCompanionReferenceBackground
public import NHBandPoisson.CrossoverArcPhysicalWindingMeasurable

/-! Tests of the exact centered companion background reduce to the
finite Gaussian free-coordinate law and the usual winding weight. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => (Fin l→ℝ) × (Fin l→ℝ)
local notation "Ω" => (J→ℝ) × (J→ℝ)

def crossoverArcCenteredCompanionReferenceLikelihood (k : ℕ) (m : ℤ) (x : V) : ℂ :=
  let W := (k+1:ℝ)
  let b := crossoverRankOneFreeArray x.1
  let y := crossoverRankOneFreeAngularArray m x
  let D := crossoverRankOneRegularSiteEdge b y 1 0
  let D₀ := ginibreFlatAugmentedSiteEdge (l+1) 0
  Complex.exp ((crossoverRankOnePositiveScalarCorrection 0 W b:ℂ)+
    crossoverRankOneAngularScalarCorrection 0 W y)*(D.det/D₀.det)*
      crossoverRankOneRegularRadialRatio k 0 y

theorem measurable_crossoverArcCenteredCompanionReferenceLikelihood (hl : 3≤l+1) (k : ℕ) (m : ℤ) :
    Measurable (crossoverArcCenteredCompanionReferenceLikelihood (l:=l) k m) := by
  let b (x : V) := crossoverRankOneFreeArray x.1
  let y := crossoverRankOneFreeAngularArray (l:=l) m
  have hb : Measurable b := (continuous_crossoverRankOneFreeArray.comp continuous_fst).measurable
  have hy : Measurable y := (continuous_crossoverRankOneFreeAngularArray m).measurable
  have hD := measurable_crossoverRankOneRegularSiteEdge hl 0 hb hy
    (measurable_const (a:=fun _ : J ↦ (1:ℂ)))
  have hp := Complex.continuous_ofReal.measurable.comp
    ((measurable_crossoverRankOnePositiveScalarCorrection 0 (k+1:ℝ)).comp hb)
  have hq := (measurable_crossoverRankOneAngularScalarCorrection 0 (k+1:ℝ)).comp hy
  have hDet := (continuous_id.matrix_det.measurable.comp hD).div_const (ginibreFlatAugmentedSiteEdge (l+1) 0).det
  have hR := (measurable_crossoverRankOneRegularRadialRatio k 0).comp hy
  exact ((Complex.continuous_exp.measurable.comp (hp.add hq)).mul hDet).mul hR

set_option maxHeartbeats 5100000 in
theorem integral_crossoverArcCenteredCompanionReferenceProduct_freeWinding_mul_test
    (hl : 3≤l+1) (k : ℕ) (m : ℤ) (f : V→ℂ) (hf : Measurable f) :
    let W := (k+1:ℝ)
    let b (x : V) := crossoverRankOneFreeArray x.1
    let y := crossoverRankOneFreeAngularArray m
    let μ := (volume : Measure (Fin l→ℝ)).prod volume
    let ν := crossoverGaussianBlockLaw (l+1)
    let T := crossoverRankOneFreeReferenceCoordinates (l:=l) 0 W
    let L := crossoverArcCenteredCompanionReferenceLikelihood (l:=l) k m
    (∫ x : V, (Real.exp (-W*periodicEnergy 0 (b x)):ℂ)*
      crossoverArcCenteredCompanionReferenceProduct k (b x) (y x)*f x ∂μ)=
      (crossoverRankOnePhysicalNormalization l k 0:ℂ)*
        (crossoverRankOneReferenceWindingWeight 0 W (l+1) m:ℂ)*
          ∫ x : Ω, L (T x)*f (T x) ∂ν.prod ν := by
  intro W b y μ ν T L
  let E (x : V) := Real.exp (-W*(quadraticRingEnergy 0 (b x)+
    quadraticRingEnergy 0 (crossoverRankOneFreeArray x.2)))
  let F (x : V) := L x*f x
  let C := (ginibreTangentFourierDeterminant l 0:ℂ)*(crossoverRankOneRadialCommonFactor k 0)^(l+1)
  let A := (crossoverRankOneReferenceWindingWeight 0 W (l+1) m:ℂ)
  let Z := ginibreScalarTangentPartition l 0 W
  have hW : 0<W := by unfold W; positivity
  have hl' : 2≤l+1 := (by decide : 2≤3).trans hl
  have hF : Measurable F := (measurable_crossoverArcCenteredCompanionReferenceLikelihood hl k m).mul hf
  have hP (x : V) : (Real.exp (-W*periodicEnergy 0 (b x)):ℂ)*
      crossoverArcCenteredCompanionReferenceProduct k (b x) (y x)*f x=
      (C*A)*((E x:ℂ)*F x) := by
    rw [crossoverArcCenteredCompanionReferenceProduct_freeWinding_eq_gaussian k m x]
    unfold F L crossoverArcCenteredCompanionReferenceLikelihood
    dsimp only
    ring
  simp_rw [hP,integral_const_mul]
  have hG := integral_crossoverRankOneFreeReference_eq_volume (q:=0) (δ:=1) (by norm_num)
    zero_lt_one le_rfl (by norm_num) hW hl' F hF
  change (∫ x : Ω,F (T x) ∂ν.prod ν) = (Z.toReal⁻¹:ℂ)^2*(∫ x : V,(E x:ℂ)*F x ∂μ) at hG
  obtain ⟨hZ,hTop,_⟩ := map_crossoverRankOneFreeReferenceCoordinates_eq_density (q:=0) (δ:=1)
    (by norm_num) zero_lt_one le_rfl (by norm_num) hW hl'
  have hNZ : (Z.toReal:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hZ,hTop⟩)
  have hI : (∫ x : V,(E x:ℂ)*F x ∂μ)=(Z.toReal:ℂ)^2*(∫ x : Ω,F (T x) ∂ν.prod ν) := by
    rw [hG,← mul_assoc,← mul_pow,mul_inv_cancel₀ hNZ,one_pow,one_mul]
  have hC : C*(Z.toReal:ℂ)^2=(crossoverRankOnePhysicalNormalization l k 0:ℂ) := by
    unfold C crossoverRankOnePhysicalNormalization
    rw [crossoverRankOneRadialCommonFactor_eq_gamma]
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),Complex.ofReal_mul,Complex.ofReal_pow]
    rfl
  rw [hI,show C*A*((Z.toReal:ℂ)^2*(∫ x : Ω,F (T x) ∂ν.prod ν))=
      (C*(Z.toReal:ℂ)^2)*A*(∫ x : Ω,F (T x) ∂ν.prod ν) by ring,hC]

end NHBandPoisson
