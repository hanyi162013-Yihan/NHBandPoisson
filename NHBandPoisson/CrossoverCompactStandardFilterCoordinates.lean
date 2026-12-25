module

public import NHBandPoisson.CrossoverCompactHeatLogStandardLaw
public import NHBandPoisson.CrossoverCompactHaarDensityQuadratic
public import NHBandPoisson.CrossoverCompactHeatDensityFirstOrder

/-! Standardization of the heat logarithms commutes with the real
cyclic inverse filter. Restoring the physical scale multiplies a
Haar quadratic by the heat step time. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "I" => (Fin k×Fin k)
local notation "V" => (I→ℝ)

def crossoverCompactHeatCoordinateLinear (t : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.pi (fun p : I ↦
    (crossoverCompactFrobeniusWeight p*Real.sqrt t) • ContinuousLinearMap.proj p)

theorem crossoverCompactHeatCoordinateLinear_apply (t : ℝ) (x : V) :
    crossoverCompactHeatCoordinateLinear t x=crossoverCompactHeatCoordinates t x := by
  funext p
  change (crossoverCompactFrobeniusWeight p*Real.sqrt t)*x p=
    crossoverCompactFrobeniusWeight p*(Real.sqrt t*x p)
  ring

theorem crossoverCompactHeatCoordinates_standardizedLog {t : ℝ} (ht : 0<t)
    (ζ : G→M) (u : G) :
    crossoverCompactHeatCoordinates t (crossoverCompactStandardizedLog ζ t u)=
      ginibreHermitianCoordinateReadout k (ζ u) := by
  funext p
  have h := mul_pos (crossoverCompactFrobeniusWeight_pos p) (Real.sqrt_pos.mpr ht)
  simp only [crossoverCompactHeatCoordinates,crossoverCompactStandardizedLog]
  rw [← mul_assoc,mul_div_cancel₀ _ h.ne']

theorem crossoverCompactHeatCoordinates_cyclicInverse_standardizedLog
    {J : Type*} (prev : J→J) {t : ℝ} (ht : 0<t) (a b : ℝ) (N : ℕ)
    (ζ : G→M) (x : J→G) (i : J) :
    crossoverCompactHeatCoordinates t
      (ginibreCyclicLinearFilterInverse prev a b N (crossoverCompactStandardizedLog ζ t ∘ x) i)=
    ginibreHermitianCoordinateReadout k
      (ginibreCyclicLinearFilterInverse prev a b N (ζ ∘ x) i) := by
  rw [← crossoverCompactHeatCoordinateLinear_apply]
  simp only [ginibreCyclicLinearFilterInverse,ginibreCyclicGeometricSum,Function.comp_apply,map_smul,
    map_sum,crossoverCompactHeatCoordinateLinear_apply,crossoverCompactHeatCoordinates_standardizedLog ht]

theorem crossoverCompactHaarLogQuadratic_cyclicInverse_standardizedLog
    {J : Type*} (prev : J→J) {t : ℝ} (ht : 0<t) (a b : ℝ) (N : ℕ)
    (ζ : G→M) (x : J→G) (i : J) :
    crossoverCompactHaarLogQuadratic (ginibreHermitianCoordinateReadout k
      (ginibreCyclicLinearFilterInverse prev a b N (ζ ∘ x) i)) =
    t*crossoverCompactStandardHaarQuadratic k
      (ginibreCyclicLinearFilterInverse prev a b N (crossoverCompactStandardizedLog ζ t ∘ x) i) := by
  rw [← crossoverCompactHeatCoordinates_cyclicInverse_standardizedLog prev ht,
    crossoverCompactHeatCoordinates_eq_smul_one,crossoverCompactHaarLogQuadratic_smul,
    Real.sq_sqrt ht.le,crossoverCompactStandardHaarQuadratic]

theorem cyclicInverse_log_eq_crossoverCompactFrobeniusCoordinates
    {J : Type*} (prev : J→J) {t : ℝ} (ht : 0<t) (a b : ℝ) (N : ℕ)
    (ζ : G→M) (hζ : ∀ u,(ζ u).IsHermitian) (x : J→G) (i : J) :
    ginibreCyclicLinearFilterInverse prev a b N (ζ ∘ x) i=
      Real.sqrt t • crossoverCompactFrobeniusCoordinates k
        (ginibreCyclicLinearFilterInverse prev a b N (crossoverCompactStandardizedLog ζ t ∘ x) i) := by
  let Y := ginibreCyclicLinearFilterInverse prev a b N (ζ ∘ x) i
  let Z := ginibreCyclicLinearFilterInverse prev a b N (crossoverCompactStandardizedLog ζ t ∘ x) i
  have hY : Y.IsHermitian := by
    change Yᴴ=Y
    simp only [Y,ginibreCyclicLinearFilterInverse,ginibreCyclicGeometricSum,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum,Function.comp_apply,star_trivial,(hζ _).eq]
  have hOne : crossoverCompactHeatCoordinates 1 Z=(fun i ↦ crossoverCompactFrobeniusWeight i*Z i) := by
    funext i
    simp only [crossoverCompactHeatCoordinates,Real.sqrt_one,one_mul]
  have hMap : ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates 1 Z)=
      crossoverCompactFrobeniusCoordinates k Z := by
    rw [ginibreHermitianCoordinateMap_apply,crossoverCompactFrobeniusCoordinates_apply,hOne]
  change Y=Real.sqrt t • crossoverCompactFrobeniusCoordinates k Z
  calc
    Y = ginibreHermitianCoordinateMap k (ginibreHermitianCoordinateReadout k Y) :=
      (ginibreHermitianCoordinateMap_readout_of_isHermitian Y hY).symm
    _ = ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates t Z) :=
      congrArg (ginibreHermitianCoordinateMap k)
        (crossoverCompactHeatCoordinates_cyclicInverse_standardizedLog prev ht a b N ζ x i).symm
    _ = _ := by rw [crossoverCompactHeatCoordinates_eq_smul_one,map_smul,hMap]

end NHBandPoisson
