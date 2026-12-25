module

public import NHBandPoisson.GinibreFrameRowClosure
public import NHBandPoisson.CrossoverPathResampling

/-! The triangular extension of a preceding prefix by a logarithmic
height and its integrated shear is continuous on path space. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,Fin k→ℂ)
local notation "Z" => C(unitInterval,ℝ)

def crossoverTriangularRowMatrix (k : ℕ) (p : M[k]×ℝ×(Fin k→ℂ)) :
    Matrix (Fin k⊕Fin 1) (Fin k⊕Fin 1) ℂ :=
  Matrix.fromBlocks p.1 0 (Matrix.replicateRow (Fin 1) (p.2.2 ᵥ* p.1))
    ((Real.exp p.2.1:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ))

theorem continuous_crossoverTriangularRowMatrix (k : ℕ) : Continuous (crossoverTriangularRowMatrix k) := by
  apply continuous_matrix
  intro i j
  cases i with
  | inl a =>
    cases j with
    | inl b => exact continuous_fst.matrix_elem a b
    | inr b => exact continuous_const
  | inr a =>
    cases j with
    | inl b =>
      change Continuous (fun p : M[k]×ℝ×(Fin k→ℂ) ↦ ∑ r,p.2.2 r*p.1 r b)
      exact continuous_finsetSum _ fun r _ ↦ ((continuous_apply r).comp continuous_snd.snd).mul
        (continuous_fst.matrix_elem r b)
    | inr b =>
      change Continuous (fun p : M[k]×ℝ×(Fin k→ℂ) ↦ (Real.exp p.2.1:ℂ)*
        (1:Matrix (Fin 1) (Fin 1) ℂ) a b)
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd.fst)).mul continuous_const

def crossoverTriangularExtendPath (k : ℕ) (p : P[k]×Z×V[k]) : P[k+1] :=
  let e : (Fin k⊕Fin 1)≃Fin (k+1) := finSumFinEquiv
  ⟨fun t ↦ (crossoverTriangularRowMatrix k (p.1 t,p.2.1 t,p.2.2 t)).submatrix e.symm e.symm,
    ((continuous_crossoverTriangularRowMatrix k).comp
      (p.1.continuous.prodMk (p.2.1.continuous.prodMk p.2.2.continuous))).matrix_submatrix _ _⟩

theorem continuous_crossoverTriangularExtendPath (k : ℕ) : Continuous (crossoverTriangularExtendPath k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let e : (Fin k⊕Fin 1)≃Fin (k+1) := finSumFinEquiv
  change Continuous (fun q : (P[k]×Z×V[k])×unitInterval ↦
    (crossoverTriangularRowMatrix k (q.1.1 q.2,q.1.2.1 q.2,q.1.2.2 q.2)).submatrix e.symm e.symm)
  exact ((continuous_crossoverTriangularRowMatrix k).comp
    ((continuous_fst.fst.eval continuous_snd).prodMk
      ((continuous_fst.snd.fst.eval continuous_snd).prodMk
        (continuous_fst.snd.snd.eval continuous_snd)))).matrix_submatrix _ _

theorem crossoverTriangularExtendPath_submatrix (k : ℕ) (p : P[k]×Z×V[k])
    (t : unitInterval) (B : M[k]ˣ) (hB : p.1 t=B.val) :
    let e : (Fin k⊕Fin 1)≃Fin (k+1) := finSumFinEquiv
    Matrix.submatrix (crossoverTriangularExtendPath k p t) e e=ginibreFrameRow B (p.2.1 t) (p.2.2 t) := by
  intro e
  change ((crossoverTriangularRowMatrix k (p.1 t,p.2.1 t,p.2.2 t)).submatrix e.symm e.symm).submatrix e e=_
  rw [Matrix.submatrix_submatrix]
  simp only [Function.comp_def,Equiv.symm_apply_apply,hB]
  rfl

end NHBandPoisson
