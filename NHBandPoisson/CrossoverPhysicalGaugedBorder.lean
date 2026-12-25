module

public import NHBandPoisson.CrossoverPhysicalRawBorder
public import NHBandPoisson.CrossoverPhysicalFlatTrace
public import NHBandPoisson.CrossoverTwoSidedBorder

/-! The physical bordered determinant has a normalized representation
in the local unitary gauge, including the two unequal normal borders. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "M" => Matrix I I ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

def crossoverPhysicalGaugedBorderNormalized (x : X) (u : J→U) (G : A) (Z : M) :
    Matrix ((P⊕P)⊕(I⊕I)) ((P⊕P)⊕(I⊕I)) ℂ :=
  let C := crossoverPhysicalRawNormals x
  let V := ginibreRingSiteFlavorUnitary u
  crossoverTwoSidedBorderNormalized G (crossoverPhysicalGaugedResidual u Z)
    ((ginibreAugmentedLeftUnitary V).val*C) (Cᴴ*(ginibreAugmentedRightUnitary V).val)

theorem det_crossoverPhysicalRawBorder_div_eq_gauged (x : X) (u : J→U)
    (G : A) (Z : M) (hG : IsUnit G.det) :
    (crossoverPhysicalRawBorder x
      (crossoverRingUngaugeAugmented u G+ginibreResidualOffDiagonal Z)).det/G.det=
      (1+crossoverPhysicalGaugedBorderNormalized x u G Z).det := by
  let V := ginibreRingSiteFlavorUnitary u
  let L := ginibreAugmentedLeftUnitary V
  let R := ginibreAugmentedRightUnitary V
  let C := crossoverPhysicalRawNormals x
  let A₀ := crossoverRingUngaugeAugmented u G+ginibreResidualOffDiagonal Z
  have hPhase : L.val.det*R.val.det=1 := by
    have h : V.val.det*V.valᴴ.det=1 := by rw [← Matrix.det_mul,complexUnitary_mul_conjTranspose,Matrix.det_one]
    change (Matrix.fromBlocks (1:M) 0 0 V.val).det*(Matrix.fromBlocks V.valᴴ 0 0 (1:M)).det=1
    simpa only [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,mul_one] using h
  have hA : L.val*A₀*R.val=G+crossoverPhysicalGaugedResidual u Z := by
    unfold A₀ crossoverRingUngaugeAugmented
    rw [Matrix.mul_add,Matrix.add_mul]
    have hL : L.val*((L.valᴴ*G*R.valᴴ))*R.val=G := by
      calc
        _ = (L.val*L.valᴴ)*G*(R.valᴴ*R.val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [complexUnitary_mul_conjTranspose,complexUnitary_conjTranspose_mul,
          Matrix.one_mul,Matrix.mul_one]
    rw [hL]
    exact congrArg (G+·) (ginibreRing_gauge_residual u Z)
  have hT := det_crossoverTwoSidedBorder_transform A₀ L.val R.val C Cᴴ hPhase
  rw [hA] at hT
  change (Matrix.fromBlocks (0:Matrix (P⊕P) (P⊕P) ℂ) Cᴴ C A₀).det/G.det=_
  rw [← hT,det_crossoverTwoSidedBorder_div_eq _ _ _ _ hG]
  rfl

theorem trace_crossoverPhysicalGaugedBorderNormalized (x : X) (u : J→U)
    (G : A) (Z : M) :
    (crossoverPhysicalGaugedBorderNormalized x u G Z).trace=
      -(Fintype.card (P⊕P):ℂ)+(G⁻¹*crossoverPhysicalGaugedResidual u Z).trace := by
  exact trace_crossoverTwoSidedBorderNormalized _ _ _ _

end NHBandPoisson
