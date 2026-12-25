module

public import NHBandPoisson.CrossoverTriangularPathAssembly

/-! Multiplication in triangular row coordinates transports the
right factor's shear by the inverse of the left prefix matrix. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverTriangularRowMatrix_mul (k : ℕ) (A B : M[k]) (hA : IsUnit A.det)
    (a b : ℝ) (u v : Fin k→ℂ) :
    crossoverTriangularRowMatrix k (A,a,u)*crossoverTriangularRowMatrix k (B,b,v)=
      crossoverTriangularRowMatrix k (A*B,a+b,u+(Real.exp a:ℂ) • (v ᵥ* A⁻¹)) := by
  let U := Matrix.replicateRow (Fin 1) (u ᵥ* A)
  let V := Matrix.replicateRow (Fin 1) (v ᵥ* B)
  let C := Matrix.replicateRow (Fin 1) ((u+(Real.exp a:ℂ) • (v ᵥ* A⁻¹)) ᵥ* (A*B))
  let d := (Real.exp a:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ)
  let e := (Real.exp b:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ)
  change Matrix.fromBlocks A 0 U d*Matrix.fromBlocks B 0 V e =
    Matrix.fromBlocks (A*B) 0 C ((Real.exp (a+b):ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ))
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  have hC : U*B+d*V=C := by
    unfold d
    rw [Matrix.smul_mul,Matrix.one_mul]
    ext i j
    have hu : (U*B) i j=(u ᵥ* (A*B)) j := by
      change ((u ᵥ* A) ᵥ* B) j=_
      rw [Matrix.vecMul_vecMul]
    rw [Matrix.add_apply,hu,Matrix.smul_apply]
    unfold C V
    rw [Matrix.replicateRow_apply,Matrix.replicateRow_apply,Matrix.add_vecMul,Matrix.smul_vecMul,
      Matrix.vecMul_vecMul,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hA,Matrix.one_mul]
    rfl
  rw [hC]
  congr 1
  unfold d e
  rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,← Complex.ofReal_mul,← Real.exp_add]

theorem crossoverTriangularRowWeight_mul_left (k : ℕ) (A B : M[k]) (a b : ℝ) :
    (Real.exp (a+b):ℂ) • (A*B)⁻¹ =
      ((Real.exp b:ℂ) • B⁻¹) * ((Real.exp a:ℂ) • A⁻¹) := by
  rw [Matrix.mul_inv_rev,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,← Real.exp_add,
    add_comm a b]

end NHBandPoisson
