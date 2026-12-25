module

public import NHBandPoisson.CrossoverArcGaussianCompanionMoments
public import NHBandPoisson.CrossoverArcPhysicalGaussianReduction
public import NHBandPoisson.CrossoverArcSpatialWeightTransfer
public import NHBandPoisson.CrossoverArcDiscreteOccupation

/-! For the actual interval mark the finite physical Gaussian formula is
exactly the product of three regular-chart observables. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => (J→ℝ) × (J→ℝ)

def crossoverArcIntervalGauge (d : unitInterval) (a : J→ℂ) (w : ℂ) : ℂ :=
  -(w*conj ((∑ i∈crossoverArcDiscreteInterval l d,a i)/(l+1:ℂ)))

def crossoverArcCutGaussianSpatialWeight (ρ : ℝ) (k : ℕ) (m : ℤ) (d : unitInterval) (w : ℂ) (a : J→ℂ) (x : Ω) : ℂ :=
  let W := (k+1:ℝ)
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  crossoverArcCenterSpatialWeight ρ k m (crossoverArcDiscreteInterval l d) a ε w
    (crossoverArcGaussianCompanionCoordinates W x)

theorem crossoverArcGaussianSector_interval_eq (ρ : ℝ) (k : ℕ) (m : ℤ) (d : unitInterval) (w : ℂ)
    (a : J→ℂ) (x : Ω) :
    let W := (k+1:ℝ)
    let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
    let β i := ε*a i
    let g (i : J) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
    let T := crossoverRankOneFreeReferenceCoordinates (l:=l) 0 W
    crossoverArcCenteredCompanionReferenceLikelihood k m (T x)*
      crossoverArcRegularSpatialTest ρ k m β g (ε*w) (crossoverArcIntervalGauge d a w) (fun _ ↦ 1) (T x)=
      (crossoverArcCutPhysicalBackground ρ k m x*crossoverArcCutGaussianCompanion ρ k m w d a x)*
        crossoverArcCutGaussianSpatialWeight ρ k m d w a x := by
  intro W ε β g T
  let π := crossoverArcGaussianCompanionCoordinates (l:=l) W
  let b := crossoverRankOneScalarReference 0 W x.1
  let y (i : J) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  have hb : crossoverRankOneFreeArray (T x).1=b := crossoverRankOneFreeArray_reference_eq _ _ _
  have hy : crossoverRankOneFreeAngularArray m (T x)=y := by
    unfold crossoverRankOneFreeAngularArray y
    rw [show crossoverRankOneFreeArray (T x).2=crossoverRankOneScalarReference 0 W x.2 from crossoverRankOneFreeArray_reference_eq _ _ _]
  let S := crossoverRankOneRegularChartReference (l:=l) ρ k 0 m
  have hS : x∈S ↔ ∀ i,|b i|+|y i|≤ρ := by
    simp only [S,crossoverRankOneRegularChartReference,b,y,W,mem_ofPred_eq,norm_zero,
      zero_pow (by decide : (2:ℕ)≠0),Nat.cast_add_one]
  have he₁ : T x∈crossoverRankOneFreeRegularChart ρ m ↔ x∈S := by
    change (∀ i,|crossoverRankOneFreeArray (T x).1 i|+|crossoverRankOneFreeAngularArray m (T x) i|≤ρ) ↔ _
    rw [hb,hy,hS]
  have he₂ : π x∈crossoverArcCenterRegularReferenceChart W m ρ ↔ x∈S := hS.symm
  let A := crossoverArcDiscreteInterval l d
  have hg : (fun i : J ↦ if i∈A then (1:ℂ) else 0)=g := funext fun i ↦ (crossoverArcIntervalMark_mesh_eq d i).symm
  have hv (p : ℝ) : p-2*(crossoverArcIntervalGauge d a w).re = p+2*(w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re := by
    simp only [crossoverArcIntervalGauge,A,Complex.neg_re,mul_neg,sub_neg_eq_add]
  simp only [crossoverArcRegularSpatialTest,crossoverArcCutPhysicalBackground,crossoverArcCutGaussianCompanion,
    crossoverArcCutGaussianSpatialWeight,crossoverArcCenterSpatialWeight]
  by_cases h : x∈S
  · rw [indicator_of_mem (he₁.mpr h),indicator_of_mem h,indicator_of_mem h,indicator_of_mem (he₂.mpr h)]
    rw [hb,hy]
    change _*(crossoverArcPhysicalSpatialMultiplier k β g (ε*w) _ b y*
      crossoverArcCenteredCompanionReadout b y β g (ε*w) (crossoverArcCompanionRadialMean k β g (ε*w) y)*1) =
      (_*crossoverArcCenteredCompanionReadout b y β g (ε*w) (crossoverArcCompanionRadialMean k β g (ε*w) y))*
        crossoverArcGaugedSpatialMultiplier k A a ε w b y
    rw [mul_one,hv]
    unfold crossoverArcGaugedSpatialMultiplier
    rw [hg]
    dsimp only [β,T,W,crossoverArcPhysicalBackgroundPathPair]
    ac_rfl
  · rw [indicator_of_notMem (mt he₁.mp h),indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem (mt he₂.mp h)]
    simp

end NHBandPoisson
