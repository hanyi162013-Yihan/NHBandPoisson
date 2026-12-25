module

public import NHBandPoisson.Eigenvalues
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import Mathlib.RingTheory.Polynomial.Vieta

/-! Elimination of the unordered roots of the characteristic polynomial
from polynomial obstructions to the rank of a Schur flag. -/

@[expose] public noncomputable section

open MvPolynomial
open scoped BigOperators

namespace NHBandPoisson

variable {η : Type*} {n : ℕ}

abbrev SchurRankCoefficient (η : Type*) := MvPolynomial η ℂ

/-- The elementary symmetric polynomials of characteristic roots are
polynomial functions of the underlying matrix coordinates. -/
def schurRankRootCoefficient (M : Matrix (Fin n) (Fin n) (SchurRankCoefficient η))
    (i : Fin n) : SchurRankCoefficient η :=
  (-1) ^ (i.val+1) * M.charpoly.coeff (n - (i.val+1))

theorem eval_schurRankRootCoefficient
    (M : Matrix (Fin n) (Fin n) (SchurRankCoefficient η))
    (x : η → ℂ) (z : Fin n → ℂ)
    (hz : Finset.univ.val.map z = (M.map (MvPolynomial.eval x)).charpoly.roots)
    (i : Fin n) :
    MvPolynomial.eval x (schurRankRootCoefficient M i) =
      (Finset.univ.val.map z).esymm (i.val+1) := by
  let A := M.map (MvPolynomial.eval x)
  have h : M.charpoly.map (MvPolynomial.eval x) = A.charpoly :=
    (Matrix.charpoly_map M (MvPolynomial.eval x)).symm
  unfold schurRankRootCoefficient
  rw [map_mul,map_pow,map_neg,map_one,
    ← Polynomial.coeff_map (MvPolynomial.eval x),h,hz]
  have hi : i.val+1 ≤ n := Nat.succ_le_of_lt i.isLt
  have hq : A.charpoly.natDegree = n := by simp
  rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits A.charpoly),
    A.charpoly_monic.leadingCoeff,one_mul,hq,Nat.sub_sub_self hi,
    ← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  rw [hq]
  exact Nat.sub_le _ _

/-- A symmetric polynomial in the characteristic roots, with arbitrary
polynomial matrix coefficients, is itself a polynomial in the entries. -/
theorem exists_schurRankEliminant
    (M : Matrix (Fin n) (Fin n) (SchurRankCoefficient η))
    (p : MvPolynomial (Fin n) (SchurRankCoefficient η)) (hp : p.IsSymmetric) :
    ∃ P : SchurRankCoefficient η, ∀ (x : η → ℂ) (z : Fin n → ℂ),
      Finset.univ.val.map z = (M.map (MvPolynomial.eval x)).charpoly.roots →
      MvPolynomial.eval x P = p.eval₂ (MvPolynomial.eval x) z := by
  classical
  obtain ⟨Q,hQ⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n)
    (R := SchurRankCoefficient η) (n := n) (by simp) ⟨p,hp⟩
  have hP : MvPolynomial.aeval (fun i : Fin n ↦
      MvPolynomial.esymm (Fin n) (SchurRankCoefficient η) (i.val+1)) Q = p := by
    rw [← MvPolynomial.esymmAlgHom_apply,hQ]
  refine ⟨MvPolynomial.eval (schurRankRootCoefficient M) Q,?_⟩
  intro x z hz
  rw [← hP,MvPolynomial.aeval_def]
  change (MvPolynomial.eval x) (Q.eval₂ (RingHom.id _) (schurRankRootCoefficient M)) =
    (Q.eval₂ MvPolynomial.C (fun i : Fin n ↦
      MvPolynomial.esymm (Fin n) (SchurRankCoefficient η) (i.val+1))).eval₂ (MvPolynomial.eval x) z
  let ev := MvPolynomial.eval₂Hom (MvPolynomial.eval x) z
  have hl := MvPolynomial.hom_eval₂ Q (RingHom.id _) (MvPolynomial.eval x)
    (schurRankRootCoefficient M)
  have hr := MvPolynomial.hom_eval₂ Q MvPolynomial.C ev (fun i : Fin n ↦
    MvPolynomial.esymm (Fin n) (SchurRankCoefficient η) (i.val+1))
  change (MvPolynomial.eval x) (Q.eval₂ (RingHom.id _) (schurRankRootCoefficient M)) =
    ev (Q.eval₂ MvPolynomial.C _)
  rw [hl,hr]
  have hCoeff : ev.comp MvPolynomial.C = MvPolynomial.eval x := by
    apply RingHom.ext
    intro a
    exact MvPolynomial.eval₂Hom_C _ _ _
  rw [RingHom.comp_id,hCoeff]
  congr 1
  funext i
  rw [eval_schurRankRootCoefficient M x z hz i]
  unfold ev MvPolynomial.esymm
  simp only [map_sum,map_prod,MvPolynomial.eval₂Hom_X']
  exact Finset.esymm_map_val z _ _

end NHBandPoisson
