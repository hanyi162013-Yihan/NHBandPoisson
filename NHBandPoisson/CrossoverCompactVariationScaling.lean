module

public import NHBandPoisson.CrossoverCompactNestedVariationMoments
public import NHBandPoisson.CrossoverCompactInverseQuadratic
public import NHBandPoisson.CrossoverCompactStandardFilterCoordinates

/-! Restoring the physical heat scale multiplies the quartic inverse
variation by the square of the step time. The two BCH weights supply
the separate product of the filter coefficients. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ} {J : Type*}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem ginibreCyclicLinearFilterInverse_smul_input {E : Type*}
    [AddCommGroup E] [Module ℝ E] (p : J→J) (a b : ℝ) (L : ℕ) (r : ℝ) (z : J→E) (i : J) :
    ginibreCyclicLinearFilterInverse p a b L (r • z) i=
      r • ginibreCyclicLinearFilterInverse p a b L z i := by
  have h (d : ℝ) :
      ginibreCyclicGeometricSum p d L (r • z) i=r • ginibreCyclicGeometricSum p d L z i := by
    simp only [ginibreCyclicGeometricSum,Pi.smul_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm (d^j) r (z (p^[j] i))
  simp only [ginibreCyclicLinearFilterInverse,h]
  exact smul_comm _ _ _

theorem crossoverAngularMixedCubicVariation_smul (r s : ℝ) (X Y A B : M) :
    crossoverAngularMixedCubicVariation (r • X) (r • Y) (s • A) (s • B)=
      (s*r^2) • crossoverAngularMixedCubicVariation X Y A B := by
  simp only [crossoverAngularMixedCubicVariation,pow_two,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_smul,← smul_add,← smul_sub,mul_assoc]
  congr 1
  ring

theorem crossoverCompactNestedVariation_weighted_smul (p : J→J) (a b : ℝ) (L : ℕ)
    (r : ℝ) (z : J→M) (i : J) :
    let Ψ := ginibreCyclicLinearFilterInverse p a b L
    let Y := Ψ (r • z)
    let Q := Ψ (crossoverCompactFilteredCommutator p a b Y)
    crossoverAngularMixedCubicVariation (Y (p i)) (Y i) (-(Q (p i))) (-(Q i))=
      (a*b*r^4) • crossoverCompactNestedVariation p a b L z i := by
  intro Ψ Y Q
  let V := Ψ z
  let C (j : J) := ginibreAngularBCHCommutator (V (p j)) (V j)
  have hY (j : J) : Y j=r • V j := ginibreCyclicLinearFilterInverse_smul_input p a b L r z j
  have hC : crossoverCompactFilteredCommutator p a b Y=(a*b*r^2) • C := by
    funext j
    simp only [crossoverCompactFilteredCommutator,hY,ginibreAngularBCHCommutator_smul_left,
      ginibreAngularBCHCommutator_smul_right,Pi.smul_apply,smul_smul,C]
    congr 1
    ring
  have hQ (j : J) : Q j=(a*b*r^2) • Ψ C j := by
    change Ψ (crossoverCompactFilteredCommutator p a b Y) j=_
    rw [hC]
    exact ginibreCyclicLinearFilterInverse_smul_input p a b L (a*b*r^2) C j
  rw [hY,hY,hQ,hQ,← smul_neg,← smul_neg,crossoverAngularMixedCubicVariation_smul]
  change _=(a*b*r^4) • crossoverAngularMixedCubicVariation
    (V (p i)) (V i) (-(Ψ C (p i))) (-(Ψ C i))
  congr 1
  ring

theorem crossoverCompactFrobeniusCoordinates_standardizedLog_smul {t : ℝ} (ht : 0<t)
    (ζ : G→M) (hζ : ∀ u,(ζ u).IsHermitian) (u : G) :
    Real.sqrt t • crossoverCompactFrobeniusCoordinates k (crossoverCompactStandardizedLog ζ t u)=ζ u := by
  let z := crossoverCompactStandardizedLog ζ t u
  have hOne : crossoverCompactHeatCoordinates 1 z=(fun i ↦ crossoverCompactFrobeniusWeight i*z i) := by
    funext i
    simp only [crossoverCompactHeatCoordinates,Real.sqrt_one,one_mul]
  have hMap : ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates 1 z)=
      crossoverCompactFrobeniusCoordinates k z := by
    rw [ginibreHermitianCoordinateMap_apply,crossoverCompactFrobeniusCoordinates_apply,hOne]
  change Real.sqrt t • crossoverCompactFrobeniusCoordinates k z=ζ u
  rw [← hMap,← map_smul,← crossoverCompactHeatCoordinates_eq_smul_one]
  exact (congrArg (ginibreHermitianCoordinateMap k)
    (crossoverCompactHeatCoordinates_standardizedLog ht ζ u)).trans
    (ginibreHermitianCoordinateMap_readout_of_isHermitian (ζ u) (hζ u))

theorem crossoverCompactNestedVariation_physical {t : ℝ} (ht : 0<t)
    (p : J→J) (a b : ℝ) (L : ℕ) (ζ : G→M) (hζ : ∀ u,(ζ u).IsHermitian) (x : J→G) (i : J) :
    let Ψ := ginibreCyclicLinearFilterInverse p a b L
    let Y := Ψ (ζ ∘ x)
    let Q := Ψ (crossoverCompactFilteredCommutator p a b Y)
    let z := crossoverCompactFrobeniusCoordinates k ∘ crossoverCompactStandardizedLog ζ t
    crossoverAngularMixedCubicVariation (Y (p i)) (Y i) (-(Q (p i))) (-(Q i))=
      (a*b*t^2) • crossoverCompactNestedVariation p a b L (z ∘ x) i := by
  intro Ψ Y Q z
  have h : ζ ∘ x=Real.sqrt t • (z ∘ x) := by
    funext j
    exact (crossoverCompactFrobeniusCoordinates_standardizedLog_smul ht ζ hζ (x j)).symm
  have he := crossoverCompactNestedVariation_weighted_smul p a b L (Real.sqrt t) (z ∘ x) i
  have hPow : (Real.sqrt t)^4=t^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt ht.le]
  change crossoverAngularMixedCubicVariation
    (Ψ (ζ ∘ x) (p i)) (Ψ (ζ ∘ x) i)
    (-(Ψ (crossoverCompactFilteredCommutator p a b (Ψ (ζ ∘ x))) (p i)))
    (-(Ψ (crossoverCompactFilteredCommutator p a b (Ψ (ζ ∘ x))) i))=_
  rw [h,← hPow]
  exact he

end NHBandPoisson
