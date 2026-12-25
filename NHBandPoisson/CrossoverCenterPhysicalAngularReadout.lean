module

public import NHBandPoisson.CrossoverCenterPhysicalJointDeterminant
public import NHBandPoisson.GinibreFrameQuadraticLawIdentification
public import NHBandPoisson.CrossoverCenterPhysicalMixedTrace
public import NHBandPoisson.CrossoverIndependentEdgeGauge
public import NHBandPoisson.GinibreClosedHeightReadout
public import NHBandPoisson.GinibreRingClosedFrameEnergy

/-! The compact heat chart records right increments. Their conjugates
by the closed height field give the left logarithms of the physical
gauged augmentation. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V" => (J×(F×F)→ℝ)
local notation "U" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

def crossoverCenterPhysicalAngularLog (a : G) (Z : V) (i : J) : M :=
  let u := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z) i
  u.val*ginibreCyclicCoordinateMatrix Z i*u.valᴴ

theorem isHermitian_crossoverCenterPhysicalAngularLog (a : G) (Z : V) (i : J) :
    (crossoverCenterPhysicalAngularLog a Z i).IsHermitian := by
  unfold crossoverCenterPhysicalAngularLog Matrix.IsHermitian
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    (isHermitian_ginibreCyclicCoordinateMatrix Z i).eq,Matrix.mul_assoc]

theorem trace_crossoverCenterPhysicalAngularLog (a : G) (Z : V) (i : J) :
    (crossoverCenterPhysicalAngularLog a Z i).trace=(ginibreCyclicCoordinateMatrix Z i).trace := by
  unfold crossoverCenterPhysicalAngularLog
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul]

set_option maxHeartbeats 3000000 in
theorem crossoverCenterPhysicalAngular_eq_relativeUnitary (a : G) (Z : V)
    (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1) (i : J) :
    let u := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z)
    crossoverCenterPhysicalAngular (crossoverCenterPhysicalAngularLog a Z) i =
      ginibreRingRelativeUnitary u i (finRotate (l+1) i) := by
  intro u
  let γ := crossoverCompactDecodedChartIncrements Z
  have hStep : u (finRotate (l+1) i)=u i*γ i := ginibreClosedHeightReadout_rotate a γ hZ i
  have hInv : (u i).val⁻¹=(u i).valᴴ :=
    Matrix.inv_eq_right_inv (complexUnitary_mul_conjTranspose (u i))
  have hAdj : (γ i).valᴴ=ginibreMatrixExponential ((-Complex.I) • ginibreCyclicCoordinateMatrix Z i) := by
    change (ginibreMatrixExponential (Complex.I • ginibreCyclicCoordinateMatrix Z i))ᴴ=_
    rw [ginibreMatrixExponential_conjTranspose,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,
      (isHermitian_ginibreCyclicCoordinateMatrix Z i).eq]
  have hScale : (-Complex.I) • crossoverCenterPhysicalAngularLog a Z i =
      (u i).val*((-Complex.I) • ginibreCyclicCoordinateMatrix Z i)*(u i).val⁻¹ := by
    simp only [crossoverCenterPhysicalAngularLog,u,Matrix.mul_smul,Matrix.smul_mul,hInv]
  have hU : IsUnit (u i).val := ⟨⟨(u i).val,(u i).valᴴ,
    complexUnitary_mul_conjTranspose (u i),complexUnitary_conjTranspose_mul (u i)⟩,rfl⟩
  rw [crossoverCenterPhysicalAngular,hScale,ginibreMatrixExponential,
    Matrix.exp_conj _ _ hU,hInv]
  rw [ginibreRingRelativeUnitary,hStep]
  change (u i).val*(ginibreMatrixExponential ((-Complex.I) • ginibreCyclicCoordinateMatrix Z i)) *
    (u i).valᴴ=(u i).val*((u i).val*(γ i).val)ᴴ
  rw [← hAdj,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem crossoverCenterPhysicalEdgeRatio_leftLog_eq_gauged (x : U) (a : G) (Z : V)
    (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1) :
    let u := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z)
    let y := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout x)
    crossoverCenterPhysicalEdgeRatio y (crossoverCenterPhysicalAngularLog a Z)=
      (ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x)
        (fun _ ↦ 1) u 0).det / (ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:Matrix (F×F) (F×F) ℂ)).det := by
  intro u y
  have hBack : crossoverCenterPhysicalBackward y=ginibrePhysicalFrameBackward x := by
    funext i
    exact (ginibreFramePhysicalPrefix_relative_fields x i).1.symm
  have hForward : crossoverCenterPhysicalForward y=ginibrePhysicalFrameForward x := by
    funext i
    exact (ginibreFramePhysicalPrefix_relative_fields x i).2.symm
  have hRel : crossoverCenterPhysicalAngular (crossoverCenterPhysicalAngularLog a Z)=
      fun i ↦ ginibreRingRelativeUnitary u i (finRotate (l+1) i) :=
    funext fun i ↦ crossoverCenterPhysicalAngular_eq_relativeUnitary a Z hZ i
  unfold crossoverCenterPhysicalEdgeRatio
  rw [hBack,hForward,hRel,crossoverLocalGaugedAugmented_eq]

theorem crossoverCenterPhysicalMixedTraceLog_leftLog (x : J→HermitianMatrixCoordinates (k+1))
    (a : G) (Z : V) :
    crossoverCenterPhysicalMixedTraceLog x (crossoverCenterPhysicalAngularLog a Z)=
      crossoverCenterPhysicalMixedTraceLog x (ginibreCyclicCoordinateMatrix Z) := by
  rw [crossoverCenterPhysicalMixedTraceLog_eq_scalar_lags,
    crossoverCenterPhysicalMixedTraceLog_eq_scalar_lags]
  simp only [Matrix.trace_smul,trace_crossoverCenterPhysicalAngularLog]

end NHBandPoisson
