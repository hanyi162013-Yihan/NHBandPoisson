module

public import BernoulliLinearAlgebra.AllMinors
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Norm

/-! # A largest nonsingular column minor of an actual coisometry

Cauchy--Binet proves existence. Maximization is over all column tuples;
nonzero determinant then proves that the maximizing tuple is injective.
-/

@[expose] public section
noncomputable section
open Matrix Set.powersetCard
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def fullFiniteRowSet (r : ℕ) : Set.powersetCard (Fin r) r := ⟨Finset.univ, by simp⟩

theorem fullFiniteRowSet_identity_minor (r : ℕ) :
    BernoulliLinearAlgebra.minor r (1 : Matrix (Fin r) (Fin r) ℂ) (fullFiniteRowSet r) (fullFiniteRowSet r) = 1 := by
  let e := ofFinEmbEquiv.symm (fullFiniteRowSet r)
  have hMat : (1 : Matrix (Fin r) (Fin r) ℂ).submatrix e e = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
  change ((1 : Matrix (Fin r) (Fin r) ℂ).submatrix e e).det = 1
  rw [hMat, Matrix.det_one]

theorem coisometry_has_nonsingular_column_minor {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) :
    ∃ c : Fin r → Fin k, Function.Injective c ∧ (P.submatrix id c).det ≠ 0 := by
  let s := fullFiniteRowSet r
  have h := BernoulliLinearAlgebra.minor_mul r P P.conjTranspose s s
  rw [hP, fullFiniteRowSet_identity_minor] at h
  have hExists : ∃ t : Set.powersetCard (Fin k) r, BernoulliLinearAlgebra.minor r P s t ≠ 0 := by
    by_contra hn
    push_neg at hn
    simp only [hn, zero_mul, Finset.sum_const_zero] at h
    exact one_ne_zero h
  obtain ⟨t, ht⟩ := hExists
  let e := ofFinEmbEquiv.symm s
  let c := ofFinEmbEquiv.symm t
  let ePerm : Equiv.Perm (Fin r) := Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
  refine ⟨c, c.injective, ?_⟩
  have hReindex : (P.submatrix e c).det = (Equiv.Perm.sign ePerm : ℂ) * (P.submatrix id c).det := by
    exact Matrix.det_permute ePerm (P.submatrix id c)
  have hDet : (P.submatrix e c).det ≠ 0 := ht
  rw [hReindex] at hDet
  exact (mul_ne_zero_iff.mp hDet).2

theorem coisometry_maximal_column_minor {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) :
    ∃ c : Fin r → Fin k, Function.Injective c ∧ (P.submatrix id c).det ≠ 0 ∧
      ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖ := by
  classical
  obtain ⟨c0, hc0, hDet0⟩ := coisometry_has_nonsingular_column_minor P hP
  letI : Nonempty (Fin r → Fin k) := ⟨c0⟩
  obtain ⟨c, _, hMax⟩ := Finset.univ.exists_max_image (fun d : Fin r → Fin k => ‖(P.submatrix id d).det‖)
    Finset.univ_nonempty
  have hDet : (P.submatrix id c).det ≠ 0 := by
    have hPos := norm_pos_iff.mpr hDet0
    have hLe := hMax c0 (Finset.mem_univ c0)
    exact norm_pos_iff.mp (hPos.trans_le hLe)
  have hc : Function.Injective c := by
    intro i j hij
    by_contra hne
    apply hDet
    exact Matrix.det_zero_of_column_eq hne (fun row => by simp only [Matrix.submatrix_apply, hij])
  exact ⟨c, hc, hDet, fun d => hMax d (Finset.mem_univ d)⟩

end PeriodicBands
