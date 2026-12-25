module

public import NHBandPoisson.GaussianRankOneDeterminantDuality
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The spatial-rank-one channels and the two flavor blocks of the finite determinant duality. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ComplexConjugate BigOperators

namespace NHBandPoisson

variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J] {m k : ℕ}
local notation "Spatial" => Fin m → ℂ
local notation "Flavor" => Fin m × Fin k

abbrev GinibreFlavorIndex (T : Type*) (k : ℕ) := (T × Fin k) ⊕ (T × Fin k)

abbrev GinibreDualityFlavorIndex (m k : ℕ) := GinibreFlavorIndex (Fin m) k

def ginibreDualityFlavorVector (a : Fin k) (v : Spatial) (p : Flavor) : ℂ :=
  if p.2 = a then v p.1 else 0

def ginibreDualityFlavorLeft (a : Fin k) (v : Spatial) : GinibreDualityFlavorIndex m k → ℂ :=
  Sum.elim (ginibreDualityFlavorVector a v) (fun _ ↦ 0)

def ginibreDualityFlavorRight (a : Fin k) (v : Spatial) : GinibreDualityFlavorIndex m k → ℂ :=
  Sum.elim (fun _ ↦ 0) (ginibreDualityFlavorVector a v)

def ginibreDualitySpatialNoise (u : S → I → Spatial) (v : S → J → Spatial)
    (g : S × (I × J) → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ p : S × (I × J), g p • vecMulVec (u p.1 p.2.1) (fun y ↦ conj (v p.1 p.2.2 y))

def ginibreDualityGram (v : I → Spatial) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ j, vecMulVec (v j) (fun y ↦ conj (v j y))

def ginibreDualityFlavorDiagonal (D : Matrix (Fin m) (Fin m) ℂ) (z : Fin k → ℂ) :
    Matrix (GinibreDualityFlavorIndex m k) (GinibreDualityFlavorIndex m k) ℂ :=
  Matrix.fromBlocks (Matrix.blockDiagonal (fun a ↦ z a • (1 : Matrix (Fin m) (Fin m) ℂ) - D))
    0 0 (Matrix.blockDiagonal (fun b ↦ (z b • (1 : Matrix (Fin m) (Fin m) ℂ) - D)ᴴ))

theorem det_ginibreDualityFlavorDiagonal (D : Matrix (Fin m) (Fin m) ℂ) (z : Fin k → ℂ) :
    (ginibreDualityFlavorDiagonal D z).det =
      ((∏ a, ‖(D - z a • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖^2 : ℝ) : ℂ) := by
  unfold ginibreDualityFlavorDiagonal
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_blockDiagonal,Matrix.det_blockDiagonal]
  simp_rw [Matrix.det_conjTranspose]
  rw [← Finset.prod_mul_distrib,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro a _
  change (z a • (1 : Matrix (Fin m) (Fin m) ℂ) - D).det *
    conj (z a • (1 : Matrix (Fin m) (Fin m) ℂ) - D).det = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
    show z a • (1 : Matrix (Fin m) (Fin m) ℂ) - D = -(D-z a • 1) by abel,
    Matrix.det_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

def ginibreDualityFlavorCovarianceMatrix {T : Type*} [DecidableEq T]
    (D : Matrix T T ℂ) (z : Fin k → ℂ)
    (E B : S → Matrix T T ℂ) (q : S × (Fin k × Fin k) → ℂ) :
    Matrix (GinibreFlavorIndex T k) (GinibreFlavorIndex T k) ℂ :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal (fun a ↦ z a • (1 : Matrix T T ℂ) - D))
    (Matrix.of (fun p r : T × Fin k ↦ - ∑ i : S, E i p.1 r.1 * q (i,(p.2,r.2))))
    (Matrix.of (fun p r : T × Fin k ↦ ∑ i : S, B i p.1 r.1 * conj (q (i,(r.2,p.2)))))
    (Matrix.blockDiagonal (fun a ↦ (z a • (1 : Matrix T T ℂ) - D)ᴴ))

def ginibreDualityFlavorMatrix (D : Matrix (Fin m) (Fin m) ℂ) (z : Fin k → ℂ)
    (u : S → I → Spatial) (v : S → J → Spatial) (q : S × (Fin k × Fin k) → ℂ) :
    Matrix (GinibreDualityFlavorIndex m k) (GinibreDualityFlavorIndex m k) ℂ :=
  ginibreDualityFlavorCovarianceMatrix D z (fun i ↦ ginibreDualityGram (u i))
    (fun i ↦ ginibreDualityGram (v i)) q

def ginibreDualityFlavorEquiv (m k : ℕ) :
    Fin (Fintype.card (GinibreDualityFlavorIndex m k)) ≃ GinibreDualityFlavorIndex m k :=
  (Fintype.equivFin _).symm

def ginibreDualityFirstRow (u : S → I → Spatial) (s : S) (a : Fin k) (i : I) :
    Fin (Fintype.card (GinibreDualityFlavorIndex m k)) → ℂ :=
  ginibreDualityFlavorLeft a (u s i) ∘ ginibreDualityFlavorEquiv m k

def ginibreDualityFirstCol (u : S → I → Spatial) (s : S) (i : I) (b : Fin k) :
    Fin (Fintype.card (GinibreDualityFlavorIndex m k)) → ℂ :=
  ginibreDualityFlavorRight b (fun x ↦ -conj (u s i x)) ∘ ginibreDualityFlavorEquiv m k

def ginibreDualitySecondRow (v : S → J → Spatial) (s : S) (b : Fin k) (j : J) :
    Fin (Fintype.card (GinibreDualityFlavorIndex m k)) → ℂ :=
  ginibreDualityFlavorRight b (v s j) ∘ ginibreDualityFlavorEquiv m k

def ginibreDualitySecondCol (v : S → J → Spatial) (s : S) (j : J) (a : Fin k) :
    Fin (Fintype.card (GinibreDualityFlavorIndex m k)) → ℂ :=
  ginibreDualityFlavorLeft a (fun x ↦ -conj (v s j x)) ∘ ginibreDualityFlavorEquiv m k

end NHBandPoisson
