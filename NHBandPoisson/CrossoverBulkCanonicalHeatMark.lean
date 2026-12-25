module

public import NHBandPoisson.CrossoverBulkOrbitalChartLimit
public import NHBandPoisson.CrossoverBulkFiniteHeatReference

/-! The finite physical and limiting heat marks share their determinant
and angular phase. Only the coefficient of the microscopic exponent differs. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "Y" => J→G
local notation "V" => J×(F×F)→ℝ
local notation "R" => J→M
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "C" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "P" => G×(R×(Y×C))

theorem ginibreProductExponential_eq_bulkDecodedChartIncrements (Z : V) :
    ginibreProductExponential Z=crossoverCompactDecodedChartIncrements Z := by
  funext i
  apply Subtype.ext
  rw [ginibreProductExponential,ginibreHermitianCoordinateExp_val,
    ginibreCoordinateImaginaryMatrix_apply]
  rfl

theorem ginibreClosedHeightReadout_eq_anchor_prefix (u : G) (y : Y) :
    ginibreClosedHeightReadout u y=(fun i : J ↦ u*ginibreGroupIntervalProduct y 0 i.val) := by
  funext i
  unfold ginibreClosedHeightReadout
  rw [ginibreGroupIntervalProduct_prefix y i.isLt.le]

def crossoverBulkCanonicalHeatExponent (Z : Y→V) (a : ℂ) (u : F→ℂ) (W : ℝ)
    (x : P) : ℂ :=
  crossoverSchurShiftedRadialExponent a u W
    (ginibreClosedHeightReadout x.1 (crossoverCompactDecodedChartIncrements (Z x.2.2.1)))

def crossoverBulkCanonicalHeatDeterminant (Z : Y→V) (a : ℂ) (u : F→ℂ) (W : ℝ)
    (x : P) : ℂ :=
  let y := ginibreClosedHeightReadout x.1 (crossoverCompactDecodedChartIncrements (Z x.2.2.1))
  let z (i : F) := crossoverMicroscopicTestPoint (l+1) W a (u i)
  let c := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm x.2.2.2
  compactPhaseCharacter 1
    (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W (‖a‖^2)
      (ginibreCyclicCoordinateMatrix (Z x.2.2.1))).im*
    ginibreCanonicalShiftedSchurIntegral a z W c x.2.1 y

theorem crossoverBulkCanonicalOrbitalMark_eq_exp_mul_determinant
    (Z : Y→V) (a : ℂ) (u : F→ℂ) (W : ℝ) (x : P) :
    crossoverBulkCanonicalOrbitalMark Z a u W x =
      Complex.exp (crossoverBulkCanonicalHeatExponent Z a u W x)*
        crossoverBulkCanonicalHeatDeterminant Z a u W x := by
  unfold crossoverBulkCanonicalOrbitalMark crossoverBulkCanonicalHeatExponent
    crossoverBulkCanonicalHeatDeterminant crossoverMicroscopicTestPoint
  dsimp only
  rw [ginibreClosedHeightReadout_eq_anchor_prefix]
  ring

theorem measurable_crossoverBulkCanonicalHeatExponent (Z : Y→V) (hZ : Measurable Z)
    (a : ℂ) (u : F→ℂ) (W : ℝ) :
    Measurable (crossoverBulkCanonicalHeatExponent Z a u W) := by
  let read (x : P) : G×Y := (x.1,x.2.2.1)
  have hr : Measurable read := measurable_fst.prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  let γ (y : Y) := crossoverCompactDecodedChartIncrements (Z y)
  have hγ : Measurable γ := measurable_crossoverCompactDecodedChartIncrements.comp hZ
  let x (y : G×Y) (i : J) := y.1*ginibreGroupIntervalProduct (γ y.2) 0 i.val
  have hx := measurable_crossoverSchurShiftedRadialExponent_joint_anchor γ hγ a u W
  have he : crossoverBulkCanonicalHeatExponent Z a u W=(crossoverSchurShiftedRadialExponent a u W ∘ x) ∘ read := by
    funext z
    unfold crossoverBulkCanonicalHeatExponent
    rw [ginibreClosedHeightReadout_eq_anchor_prefix]
    rfl
  rw [he]
  exact hx.comp hr

theorem measurable_crossoverBulkCanonicalHeatDeterminant (Z : Y→V) (hZ : Measurable Z)
    (a : ℂ) (u : F→ℂ) (W : ℝ) :
    Measurable (crossoverBulkCanonicalHeatDeterminant Z a u W) := by
  let v := crossoverBulkCanonicalHeatExponent Z a u W
  have hv := measurable_crossoverBulkCanonicalHeatExponent Z hZ a u W
  let g (x : P) := Complex.exp (-v x)*crossoverBulkCanonicalOrbitalMark Z a u W x
  have hg : Measurable g := (Complex.continuous_exp.measurable.comp hv.neg).mul
    (measurable_crossoverBulkCanonicalOrbitalMark Z hZ a u W)
  convert hg using 1
  funext x
  unfold g
  rw [crossoverBulkCanonicalOrbitalMark_eq_exp_mul_determinant,← mul_assoc,← Complex.exp_add,neg_add_cancel,
    Complex.exp_zero,one_mul]

theorem crossoverBulkPhysicalHeatSchurMark_eq_rescale
    (Z : Y→V) (a : ℂ) (u : F→ℂ) (hu : (diagonal u).trace=0)
    (W : ℕ) (hW : (W:ℝ)≠(k+1:ℕ)) (x : (X×R)×(G×Y))
    (hUnit : ∀ i,IsUnit (ginibreRingRadialAngularFactor
      (ginibreClosedHeightReadout x.2.1 (ginibreProductExponential (Z x.2.2))) i).det) :
    crossoverBulkPhysicalHeatSchurMark Z a u W x =
      Complex.exp (((W/((W:ℝ)-(k+1:ℕ)):ℝ):ℂ)*
        crossoverBulkCanonicalHeatExponent Z a u (W:ℝ) (crossoverBulkHeatProductReadout x))*
      crossoverBulkCanonicalHeatDeterminant Z a u (W:ℝ) (crossoverBulkHeatProductReadout x) := by
  let y := ginibreClosedHeightReadout x.2.1 (ginibreProductExponential (Z x.2.2))
  have hEq := ginibreCenteredMicroscopicTrace_eq_rescale_shiftedRadialExponent hW a u hu y hUnit
  unfold crossoverBulkPhysicalHeatSchurMark crossoverBulkCanonicalHeatExponent crossoverBulkCanonicalHeatDeterminant
    crossoverBulkHeatProductReadout
  dsimp only
  rw [(ginibreFrameQuadraticReadoutEquiv (k+1) l).symm_apply_apply,← ginibreProductExponential_eq_bulkDecodedChartIncrements]
  rw [show ginibreCenteredMicroscopicTrace a u (W:ℝ) y=_ from hEq]
  ring

end NHBandPoisson
