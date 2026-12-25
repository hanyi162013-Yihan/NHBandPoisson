module

public import NHBandPoisson.CrossoverSourcePositiveGaussianCoordinates
public import Mathlib.LinearAlgebra.BilinearMap

/-! A bilinear coefficient of the positive stencil is a finite
combination of products of the Gaussian component coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "F" => Fin (k+1)
local notation "I" => (F×F)

def crossoverBulkPositiveCoordinateLinear : (I→ℝ)→ₗ[ℝ] X where
  toFun x := ginibreHermitianTangentOfComponents (x ∘ crossoverSourceHermitianComponentEquiv (k+1))
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext p
      apply Complex.ext <;> simp [ginibreHermitianTangentOfComponents,add_div]
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · funext p
      apply Complex.ext <;> simp [ginibreHermitianTangentOfComponents,mul_div_assoc]

theorem crossoverBulkPositiveCoordinateLinear_apply (x : I→ℝ) :
    crossoverBulkPositiveCoordinateLinear x=
      ginibreHermitianTangentOfComponents (x ∘ crossoverSourceHermitianComponentEquiv (k+1)) := rfl

def crossoverBulkPositiveNeighborLinear : (Fin 3×I→ℝ)→ₗ[ℝ] (Fin 3→X) :=
  LinearMap.pi fun s ↦ crossoverBulkPositiveCoordinateLinear.comp
    (LinearMap.pi fun p ↦ LinearMap.proj (s,p))

theorem crossoverBulkPositiveNeighborLinear_apply (x : Fin 3×I→ℝ) (s : Fin 3) :
    crossoverBulkPositiveNeighborLinear x s=
      ginibreHermitianTangentOfComponents
        ((fun p : I ↦ x (s,p)) ∘ crossoverSourceHermitianComponentEquiv (k+1)) := rfl

theorem sum_smul_bilinear_pi_single {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (Q : (A→ℝ)→ₗ[ℝ] (B→ℝ)→ₗ[ℝ] ℂ) (x : A→ℝ) (y : B→ℝ) :
    Q x y=∑ i,∑ j,((x i*y j:ℝ):ℂ)*Q (Pi.single i 1) (Pi.single j 1) := by
  have hx : (∑ i,x i • Pi.single i (1:ℝ))=x := by
    funext i
    simp [Pi.single_apply]
  have hy : (∑ j,y j • Pi.single j (1:ℝ))=y := by
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [← hx,← hy]
  simp only [map_sum,LinearMap.sum_apply,LinearMap.map_smul,LinearMap.smul_apply,
    Complex.real_smul,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end NHBandPoisson
