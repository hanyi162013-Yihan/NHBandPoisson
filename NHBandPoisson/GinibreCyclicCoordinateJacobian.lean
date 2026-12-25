module

public import NHBandPoisson.GinibreAngularLocalJacobianBlocks
public import NHBandPoisson.GinibreCyclicJacobianBlocks

/-! The derivative of the cyclic coordinate map consists exactly of the two local blocks. -/

@[expose] public noncomputable section

open Matrix ContinuousLinearMap
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J] {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (I → ℝ)
local notation "Field" => (J × I → ℝ)

def ginibreAngularCoordinateSlice (k₀ : ℕ) (i : J) :
    (J × (Fin k₀ × Fin k₀) → ℝ) →L[ℝ] (Fin k₀ × Fin k₀ → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (i,a)

def ginibreCyclicCoordinateMatrix (x : Field) (i : J) : M :=
  ginibreHermitianCoordinateMap k (ginibreAngularCoordinateSlice k i x)

def ginibreCyclicCoordinateTransfer (prev : J ≃ J) (β₀ β₁ : ℝ) (x : Field) : Field :=
  fun p ↦ ginibreHermitianCoordinateReadout k
    (ginibreHermitianLogProduct (β₀ • ginibreCyclicCoordinateMatrix x (prev p.1))
      (β₁ • ginibreCyclicCoordinateMatrix x p.1)) p.2

def ginibreCyclicCoordinateDerivative (prev : J ≃ J) (β₀ β₁ : ℝ) (x : Field) : Field →L[ℝ] Field :=
  ContinuousLinearMap.pi fun p ↦ (ContinuousLinearMap.proj p.2).comp
    ((ginibreAngularLocalCoordinateDerivative β₀ β₁
      (ginibreCyclicCoordinateMatrix x (prev p.1)) (ginibreCyclicCoordinateMatrix x p.1)).comp
      ((ginibreAngularCoordinateSlice k (prev p.1)).prod (ginibreAngularCoordinateSlice k p.1)))

theorem hasFDerivAt_ginibreCyclicCoordinateTransfer (prev : J ≃ J) (β₀ β₁ : ℝ) (x : Field)
    (h : ∀ i, DifferentiableAt ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
      (β₀ • ginibreCyclicCoordinateMatrix x (prev i),β₁ • ginibreCyclicCoordinateMatrix x i)) :
    HasFDerivAt (ginibreCyclicCoordinateTransfer prev β₀ β₁)
      (ginibreCyclicCoordinateDerivative prev β₀ β₁ x) x := by
  unfold ginibreCyclicCoordinateDerivative
  apply hasFDerivAt_pi.mpr
  intro p
  let pair := (ginibreAngularCoordinateSlice k (prev p.1)).prod (ginibreAngularCoordinateSlice k p.1)
  let scale := (β₀ • ginibreHermitianCoordinateMap k).prodMap (β₁ • ginibreHermitianCoordinateMap k)
  let out := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I ↦ ℝ) p.2).comp
    (ginibreHermitianCoordinateReadout k)
  have hInput := scale.hasFDerivAt.comp x pair.hasFDerivAt
  have hLocal := (h p.1).hasFDerivAt.comp x hInput
  exact out.hasFDerivAt.comp x hLocal

variable [DecidableEq J]

private theorem ginibreAngularCoordinateSlice_single (i j : J) (b : I) :
    ginibreAngularCoordinateSlice k i (Pi.single (j,b) (1:ℝ) : Field) =
      if j=i then Pi.single b (1:ℝ) else 0 := by
  funext a
  change (Pi.single (j,b) (1:ℝ) : Field) (i,a) =
    (if j=i then Pi.single b (1:ℝ) else 0 : V) a
  by_cases h : j=i
  · subst j
    simp [Pi.single_apply]
  · simp [h,Ne.symm h]

def ginibreCyclicCoordinateJacobianMatrix (prev : J ≃ J) (β₀ β₁ : ℝ) (x : Field) :
    Matrix (J × I) (J × I) ℝ :=
  Matrix.of fun p q ↦ fderiv ℝ (ginibreCyclicCoordinateTransfer prev β₀ β₁) x (Pi.single q 1) p

theorem ginibreCyclicCoordinateJacobianMatrix_eq_blocks (prev : J ≃ J) (β₀ β₁ : ℝ) (x : Field)
    (h : ∀ i, DifferentiableAt ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
      (β₀ • ginibreCyclicCoordinateMatrix x (prev i),β₁ • ginibreCyclicCoordinateMatrix x i)) :
    let ξ := ginibreCyclicCoordinateMatrix x
    ginibreCyclicCoordinateJacobianMatrix prev β₀ β₁ x =
      ginibreCyclicJacobianBlock (Equiv.refl J) (fun i ↦ ginibreAngularLocalRightBlock β₀ β₁ (ξ (prev i)) (ξ i))+
      ginibreCyclicJacobianBlock prev (fun i ↦ ginibreAngularLocalLeftBlock β₀ β₁ (ξ (prev i)) (ξ i)) := by
  let ξ := ginibreCyclicCoordinateMatrix x
  have hD := (hasFDerivAt_ginibreCyclicCoordinateTransfer prev β₀ β₁ x h).fderiv
  dsimp only
  unfold ginibreCyclicCoordinateJacobianMatrix
  rw [hD]
  ext ⟨i,a⟩ ⟨j,b⟩
  let L := ginibreAngularLocalCoordinateDerivative β₀ β₁ (ξ (prev i)) (ξ i)
  let e : V := Pi.single b 1
  change L (ginibreAngularCoordinateSlice k (prev i) (Pi.single (j,b) 1),
    ginibreAngularCoordinateSlice k i (Pi.single (j,b) 1)) a =
    (if j=i then L (0,e) a else 0)+(if j=prev i then L (e,0) a else 0)
  rw [ginibreAngularCoordinateSlice_single,ginibreAngularCoordinateSlice_single]
  have hSum : L (e,e) a = L (0,e) a+L (e,0) a := by
    have hPair : (e,e)=(0,e)+(e,0) := by simp
    rw [hPair,map_add,Pi.add_apply]
  split_ifs
  · exact hSum
  · rw [zero_add]
  · rw [add_zero]
  · change L 0 a=0+0
    rw [map_zero,Pi.zero_apply,zero_add]

end NHBandPoisson
