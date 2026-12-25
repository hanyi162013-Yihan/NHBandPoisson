module

public import NHBandPoisson.GinibreAngularRealCoordinates
public import NHBandPoisson.GinibreAngularDerivativeAtZero

/-! The two coordinate blocks of a single angular increment derivative. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (I → ℝ)

def ginibreAngularLocalCoordinateDerivative (β₀ β₁ : ℝ) (X Y : M) : V × V →L[ℝ] V :=
  (ginibreHermitianCoordinateReadout k).comp
    ((fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2) (β₀ • X,β₁ • Y)).comp
      ((β₀ • ginibreHermitianCoordinateMap k).prodMap (β₁ • ginibreHermitianCoordinateMap k)))

def ginibreAngularLocalLeftBlock (β₀ β₁ : ℝ) (X Y : M) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ ginibreAngularLocalCoordinateDerivative β₀ β₁ X Y (Pi.single j 1,0) i

def ginibreAngularLocalRightBlock (β₀ β₁ : ℝ) (X Y : M) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ ginibreAngularLocalCoordinateDerivative β₀ β₁ X Y (0,Pi.single j 1) i

def ginibreAngularLocalLeftCommutator (β₀ β₁ : ℝ) (Y : M) : Matrix I I ℝ :=
  (-β₀) • ginibreAngularCommutatorCoordinateMatrix (β₁ • Y)

def ginibreAngularLocalRightCommutator (β₀ β₁ : ℝ) (X : M) : Matrix I I ℝ :=
  β₁ • ginibreAngularCommutatorCoordinateMatrix (β₀ • X)

def ginibreAngularLocalLeftRemainder (β₀ β₁ : ℝ) (X Y : M) : Matrix I I ℝ :=
  ginibreAngularLocalLeftBlock β₀ β₁ X Y-β₀ • 1-ginibreAngularLocalLeftCommutator β₀ β₁ Y

def ginibreAngularLocalRightRemainder (β₀ β₁ : ℝ) (X Y : M) : Matrix I I ℝ :=
  ginibreAngularLocalRightBlock β₀ β₁ X Y-β₁ • 1-ginibreAngularLocalRightCommutator β₀ β₁ X

theorem ginibreAngularBCHCommutator_smul_left (r : ℝ) (X Y : M) :
    ginibreAngularBCHCommutator (r • X) Y=r • ginibreAngularBCHCommutator X Y := by
  rw [ginibreAngularBCHCommutator,ginibreAngularBCHCommutator,Matrix.smul_mul,Matrix.mul_smul,
    ← smul_sub,smul_comm (Complex.I/2) r]

theorem ginibreAngularBCHCommutator_smul_right (r : ℝ) (X Y : M) :
    ginibreAngularBCHCommutator X (r • Y)=r • ginibreAngularBCHCommutator X Y := by
  rw [ginibreAngularBCHCommutator,ginibreAngularBCHCommutator,Matrix.mul_smul,Matrix.smul_mul,
    ← smul_sub,smul_comm (Complex.I/2) r]

theorem ginibreAngularBCHCommutator_neg_swap (X Y : M) :
    ginibreAngularBCHCommutator X Y= -ginibreAngularBCHCommutator Y X := by
  rw [ginibreAngularBCHCommutator,ginibreAngularBCHCommutator,← smul_neg,neg_sub]

private theorem ginibreCoordinateReadout_scaled_basis (r : ℝ) (i j : I) :
    (ginibreHermitianCoordinateReadout k (r • ginibreHermitianCoordinateMap k (Pi.single j 1))) i =
      (r • (1:Matrix I I ℝ)) i j := by
  rw [map_smul,ginibreHermitianCoordinateReadout_leftInverse]
  simp [Matrix.one_apply,Pi.single_apply]

theorem ginibreAngularLocalLeftRemainder_apply (β₀ β₁ : ℝ) (X Y : M) (i j : I) :
    let H := β₀ • ginibreHermitianCoordinateMap k (Pi.single j 1)
    ginibreAngularLocalLeftRemainder β₀ β₁ X Y i j =
      ginibreHermitianCoordinateReadout k
        (fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
          (β₀ • X,β₁ • Y) (H,0) - (H+ginibreAngularBCHCommutator H (β₁ • Y))) i := by
  let Q := ginibreHermitianCoordinateMap k (Pi.single j 1)
  let H := β₀ • Q
  let E := fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
    (β₀ • X,β₁ • Y) (H,0)
  let rd := ginibreHermitianCoordinateReadout k
  have hC : rd (ginibreAngularBCHCommutator H (β₁ • Y)) i =
      ginibreAngularLocalLeftCommutator β₀ β₁ Y i j := by
    change rd (ginibreAngularBCHCommutator (β₀ • Q) (β₁ • Y)) i = _
    rw [ginibreAngularBCHCommutator_smul_left,ginibreAngularBCHCommutator_neg_swap Q (β₁ • Y),
      smul_neg,← neg_smul,map_smul,Pi.smul_apply,ginibreAngularLocalLeftCommutator,Matrix.smul_apply,
      ginibreAngularCommutatorCoordinateMatrix_apply]
  have hEntry : ginibreAngularLocalLeftBlock β₀ β₁ X Y i j = rd E i := by
    change rd ((fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
      (β₀ • X,β₁ • Y)) (H,β₁ • ginibreHermitianCoordinateMap k 0)) i = rd E i
    rw [map_zero,smul_zero]
  dsimp only
  rw [ginibreAngularLocalLeftRemainder,Matrix.sub_apply,Matrix.sub_apply,hEntry,
    map_sub,Pi.sub_apply,map_add,Pi.add_apply,hC]
  have hScale := ginibreCoordinateReadout_scaled_basis (k:=k) β₀ i j
  change rd H i = _ at hScale
  rw [hScale]
  ring

theorem ginibreAngularLocalRightRemainder_apply (β₀ β₁ : ℝ) (X Y : M) (i j : I) :
    let H := β₁ • ginibreHermitianCoordinateMap k (Pi.single j 1)
    ginibreAngularLocalRightRemainder β₀ β₁ X Y i j =
      ginibreHermitianCoordinateReadout k
        (fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
          (β₀ • X,β₁ • Y) (0,H) - (H+ginibreAngularBCHCommutator (β₀ • X) H)) i := by
  let Q := ginibreHermitianCoordinateMap k (Pi.single j 1)
  let H := β₁ • Q
  let E := fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
    (β₀ • X,β₁ • Y) (0,H)
  let rd := ginibreHermitianCoordinateReadout k
  have hC : rd (ginibreAngularBCHCommutator (β₀ • X) H) i =
      ginibreAngularLocalRightCommutator β₀ β₁ X i j := by
    change rd (ginibreAngularBCHCommutator (β₀ • X) (β₁ • Q)) i = _
    rw [ginibreAngularBCHCommutator_smul_right,map_smul,Pi.smul_apply,ginibreAngularLocalRightCommutator,
      Matrix.smul_apply,ginibreAngularCommutatorCoordinateMatrix_apply]
  have hEntry : ginibreAngularLocalRightBlock β₀ β₁ X Y i j = rd E i := by
    change rd ((fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
      (β₀ • X,β₁ • Y)) (β₀ • ginibreHermitianCoordinateMap k 0,H)) i = rd E i
    rw [map_zero,smul_zero]
  dsimp only
  rw [ginibreAngularLocalRightRemainder,Matrix.sub_apply,Matrix.sub_apply,hEntry,
    map_sub,Pi.sub_apply,map_add,Pi.add_apply,hC]
  have hScale := ginibreCoordinateReadout_scaled_basis (k:=k) β₁ i j
  change rd H i = _ at hScale
  rw [hScale]
  ring

theorem trace_ginibreAngularLocalCommutators_eq_zero (β₀ β₁ : ℝ) (X Y : M) :
    (ginibreAngularLocalLeftCommutator β₀ β₁ Y).trace=0 ∧
      (ginibreAngularLocalRightCommutator β₀ β₁ X).trace=0 := by
  simp [ginibreAngularLocalLeftCommutator,ginibreAngularLocalRightCommutator,
    Matrix.trace_smul,trace_ginibreAngularCommutatorCoordinateMatrix_eq_zero]

end NHBandPoisson
