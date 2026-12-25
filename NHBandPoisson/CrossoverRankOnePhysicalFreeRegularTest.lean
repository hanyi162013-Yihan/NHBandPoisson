module

public import NHBandPoisson.CrossoverRankOneFreeReferenceIntegral
public import NHBandPoisson.CrossoverRankOnePhysicalRegularAdmissibility

/-! The signed physical integrand in free increment coordinates,
with the exact radial product and the physical normal border. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => (J → ℝ) × (J → ℝ)
local notation "V" => (Fin l → ℝ) × (Fin l → ℝ)
local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneFreeAngularArray (m : ℤ) (x : V) : J → ℝ :=
  fun i ↦ crossoverRankOneFreeArray x.2 i+crossoverRankOneWindingMean (l+1) m

def crossoverRankOneFreeRegularChart (ρ : ℝ) (m : ℤ) : Set V :=
  {x | ∀ i : J, |crossoverRankOneFreeArray x.1 i|+|crossoverRankOneFreeAngularArray m x i|≤ρ}

def crossoverRankOneFreeLogPath (x : Fin l → ℝ) : P :=
  ringIncrementPathReadout (l+1) 1 ⟨crossoverRankOneFreeArray x,sum_crossoverRankOneFreeArray x⟩

theorem continuous_crossoverRankOneFreeAngularArray (m : ℤ) :
    Continuous (crossoverRankOneFreeAngularArray (l:=l) m) :=
  continuous_pi fun i ↦ (((continuous_apply i).comp continuous_crossoverRankOneFreeArray).comp continuous_snd).add_const _

theorem continuous_crossoverRankOneFreeLogPath :
    Continuous (crossoverRankOneFreeLogPath (l:=l)) :=
  (continuous_ringIncrementPathReadout _ _).comp
    (continuous_crossoverRankOneFreeArray.subtype_mk sum_crossoverRankOneFreeArray)

theorem measurableSet_crossoverRankOneFreeRegularChart (ρ : ℝ) (m : ℤ) :
    MeasurableSet (crossoverRankOneFreeRegularChart (l:=l) ρ m) := by
  let b (x : V) := crossoverRankOneFreeArray x.1
  let y := crossoverRankOneFreeAngularArray (l:=l) m
  change MeasurableSet {x : V | ∀ i : J, |b x i|+|y x i|≤ρ}
  rw [show {x : V | ∀ i : J, |b x i|+|y x i|≤ρ}=
      ⋂ i : J, {x | |b x i|+|y x i|≤ρ} by ext x; simp]
  refine MeasurableSet.iInter fun i ↦ measurableSet_le ?_ measurable_const
  exact ((((continuous_apply i).comp (continuous_crossoverRankOneFreeArray.comp continuous_fst)).abs).add
    (((continuous_apply i).comp (continuous_crossoverRankOneFreeAngularArray m)).abs)).measurable

def crossoverRankOneFreeRegularReferenceTest (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) (g : P → ℂ) : V → ℂ :=
  (crossoverRankOneFreeRegularChart ρ m).indicator fun x ↦
    let b := crossoverRankOneFreeArray x.1
    let y := crossoverRankOneFreeAngularArray m x
    let q := ‖a‖^2
    let W := ((k+1:ℕ):ℝ)
    let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
    let f := unitIntervalNormalizedExponentialPath 1 (crossoverRankOneFreeLogPath x.1)
    Complex.exp ((crossoverRankOnePositiveScalarCorrection q W b:ℂ)+
      crossoverRankOneAngularScalarCorrection q W y)*
      (D.det/(ginibreFlatAugmentedSiteEdge (l+1) a).det)*crossoverRankOnePhysicalNormalFactor a b y D*
      g f*crossoverRankOneRegularRadialRatio k q y

theorem measurable_crossoverRankOneFreeRegularReferenceTest (hL : 3≤l+1)
    (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) {g : P → ℂ} (hg : Measurable g) :
    Measurable (crossoverRankOneFreeRegularReferenceTest (l:=l) ρ k a m g) := by
  let b (x : V) := crossoverRankOneFreeArray x.1
  let y := crossoverRankOneFreeAngularArray (l:=l) m
  have hb : Measurable b := (continuous_crossoverRankOneFreeArray.comp continuous_fst).measurable
  have hy : Measurable y := (continuous_crossoverRankOneFreeAngularArray m).measurable
  have hR := (measurable_crossoverRankOneFiniteRegularMean k a).comp hy
  have hD := measurable_crossoverRankOneRegularSiteEdge hL a hb hy hR
  have hF := measurable_crossoverRankOnePhysicalNormalFactor a hb hy hD
  have hP := Complex.ofRealCLM.continuous.measurable.comp
    ((measurable_crossoverRankOnePositiveScalarCorrection (‖a‖^2) ((k+1:ℕ):ℝ)).comp hb)
  have hY := (measurable_crossoverRankOneAngularScalarCorrection (‖a‖^2) ((k+1:ℕ):ℝ)).comp hy
  have hp : Continuous (fun x : V ↦ crossoverRankOneFreeLogPath x.1) :=
    continuous_crossoverRankOneFreeLogPath.comp continuous_fst
  have hf := hg.comp (((continuous_unitIntervalNormalizedExponentialPath 1).comp hp).measurable)
  have hDet := (continuous_id.matrix_det.measurable.comp hD).div_const (ginibreFlatAugmentedSiteEdge (l+1) a).det
  exact (((((Complex.continuous_exp.measurable.comp (hP.add hY)).mul hDet).mul hF).mul hf).mul
    ((measurable_crossoverRankOneRegularRadialRatio _ _).comp hy)).indicator
      (measurableSet_crossoverRankOneFreeRegularChart ρ m)

def crossoverRankOnePhysicalFreeRegularTest (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) (g : P → ℂ) : V → ℂ :=
  (crossoverRankOneFreeRegularChart ρ m).indicator fun x ↦
    let b := crossoverRankOneFreeArray x.1
    let y := crossoverRankOneFreeAngularArray m x
    let q := ‖a‖^2
    let W := (k+1:ℝ)
    let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
    let f := unitIntervalNormalizedExponentialPath 1 (crossoverRankOneFreeLogPath x.1)
    (Real.exp (-W*periodicEnergy q b):ℂ)*crossoverRankOneOrdinaryRadialProduct k q y*
      (((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
        (crossoverRankOneCanonicalBorder b y D).det)*g f

theorem crossoverRankOneFreeRegularReferenceTest_reference_eq (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ)
    (g : P → ℂ) (x : Ω) :
    crossoverRankOneFreeRegularReferenceTest ρ k a m g
      (crossoverRankOneFreeReferenceCoordinates (‖a‖^2) ((k+1:ℕ):ℝ) x) =
      crossoverRankOneCutRegularTest ρ k a m
        (fun p ↦ g (unitIntervalNormalizedExponentialPath 1 p.1)) x*
        crossoverRankOneReferenceRadialRatio k a m x := by
  let q := ‖a‖^2
  let W := ((k+1:ℕ):ℝ)
  let u := crossoverRankOneFreeReferenceCoordinates q W x
  have hb : crossoverRankOneFreeArray u.1=crossoverRankOneScalarReference q W x.1 :=
    crossoverRankOneFreeArray_reference_eq q W x.1
  have hv : crossoverRankOneFreeArray u.2=crossoverRankOneScalarReference q W x.2 :=
    crossoverRankOneFreeArray_reference_eq q W x.2
  have hy : crossoverRankOneFreeAngularArray m u=fun i ↦ crossoverRankOneScalarReference q W x.2 i+
      crossoverRankOneWindingMean (l+1) m := by unfold crossoverRankOneFreeAngularArray; rw [hv]
  have hp : crossoverRankOneFreeLogPath u.1=crossoverRankOneScalarReferencePath q W x.1 := by
    unfold crossoverRankOneFreeLogPath crossoverRankOneScalarReferencePath
    congr 1
    exact Subtype.ext hb
  have hChart : u∈crossoverRankOneFreeRegularChart ρ m ↔ x∈crossoverRankOneRegularChartReference ρ k a m := by
    change (∀ i, |crossoverRankOneFreeArray u.1 i|+|crossoverRankOneFreeAngularArray m u i|≤ρ) ↔ _
    rw [hb,hy]
    rfl
  change crossoverRankOneFreeRegularReferenceTest ρ k a m g u=_
  by_cases hx : x∈crossoverRankOneRegularChartReference ρ k a m
  · unfold crossoverRankOneFreeRegularReferenceTest crossoverRankOneCutRegularTest
      crossoverRankOneCutRegularLikelihood crossoverRankOneCutScalarLikelihood crossoverRankOneCutDeterminantNormal
    rw [indicator_of_mem (hChart.mpr hx),indicator_of_mem hx,indicator_of_mem hx,hb,hy,hp]
    unfold crossoverRankOneScalarLogReference crossoverRankOneFiniteRegularDeterminantRatioReference
      crossoverRankOneFiniteNormalFactorReference crossoverRankOneReferencePathPair
      crossoverRankOneReferenceRadialRatio
    dsimp only
    ring
  · unfold crossoverRankOneFreeRegularReferenceTest crossoverRankOneCutRegularTest
      crossoverRankOneCutRegularLikelihood crossoverRankOneCutScalarLikelihood
    rw [indicator_of_notMem (fun h ↦ hx (hChart.mp h)),indicator_of_notMem hx,
      zero_mul,zero_mul,zero_mul]

end NHBandPoisson
