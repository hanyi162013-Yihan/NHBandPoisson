module

public import NHBandPoisson.CumulativeIncrements
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The maximal minors of the pinned cyclic incidence matrix are unimodular. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

/-- The oriented cycle incidence matrix with the vertex-zero column omitted. -/
def cycleIncidenceMatrix (R : Type*) [Ring R] (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) R :=
  Matrix.of fun e j ↦ (if finRotate (k + 1) e = j.succ then 1 else 0) -
    (if e = j.succ then 1 else 0)

private theorem sum_at_free_vertex {R : Type*} [Ring R] {k : ℕ}
    (x : Fin k → R) (v : Fin (k + 1)) :
    (∑ j, (if v = j.succ then 1 else 0) * x j) =
      Fin.cons (α := fun _ : Fin (k + 1) ↦ R) 0 x v := by
  refine Fin.cases ?_ (fun i ↦ ?_) v
  · simp [eq_comm (a := (0 : Fin (k + 1)))]
  · simp only [Fin.succ_inj, Fin.cons_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

/-- Matrix multiplication takes cyclic differences of the pinned site values. -/
theorem cycleIncidenceMatrix_mulVec {R : Type*} [Ring R] {k : ℕ}
    (x : Fin k → R) (e : Fin (k + 1)) :
    (cycleIncidenceMatrix R k *ᵥ x) e =
      Fin.cons (α := fun _ : Fin (k + 1) ↦ R) 0 x (finRotate (k + 1) e) -
        Fin.cons (α := fun _ : Fin (k + 1) ↦ R) 0 x e := by
  simp only [cycleIncidenceMatrix, Matrix.mulVec, Matrix.of_apply, dotProduct, sub_mul, Finset.sum_sub_distrib,
    sum_at_free_vertex]

private def integerIncidenceCompletion {k : ℕ} (d : Fin (k + 1)) (j : Fin k) : Fin (k + 1) → ℤ :=
  Pi.single (d.succAbove j) 1 - Pi.single d 1

private theorem sum_integerIncidenceCompletion {k : ℕ} (d : Fin (k + 1)) (j : Fin k) :
    (∑ e, integerIncidenceCompletion d j e) = 0 := by
  simp [integerIncidenceCompletion, Finset.sum_sub_distrib]

private def inverseIncidenceMinor {k : ℕ} (d : Fin (k + 1)) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦ cyclicPrefixValues (integerIncidenceCompletion d j) i.succ

private theorem incidenceMinor_mul_inverse {k : ℕ} (d : Fin (k + 1)) :
    ((cycleIncidenceMatrix ℤ k).submatrix d.succAbove id) * inverseIncidenceMinor d = 1 := by
  ext i j
  let y := integerIncidenceCompletion d j
  let x (v : Fin k) := cyclicPrefixValues y v.succ
  have hx (v : Fin (k + 1)) :
      Fin.cons (α := fun _ : Fin (k + 1) ↦ ℤ) 0 x v = cyclicPrefixValues y v := by
    refine Fin.cases ?_ (fun k ↦ ?_) v
    · exact (cyclicPrefixValues_at_zero y _).symm
    · rfl
  change (cycleIncidenceMatrix ℤ k *ᵥ x) (d.succAbove i) = (1 : Matrix (Fin k) (Fin k) ℤ) i j
  rw [cycleIncidenceMatrix_mulVec, hx, hx, cyclicPrefixValues_difference y (sum_integerIncidenceCompletion d j)]
  have hne : d.succAbove i ≠ d := Fin.succAbove_ne d i
  have heq : d.succAbove i = d.succAbove j ↔ i = j := d.succAbove_right_injective.eq_iff
  simp [y, integerIncidenceCompletion, Pi.single_apply, hne, heq, Matrix.one_apply]

/-- Deleting any cycle bond gives a minor of determinant modulus one. -/
theorem norm_det_cycleIncidenceMatrix_minor {k : ℕ} (d : Fin (k + 1)) :
    ‖((cycleIncidenceMatrix ℂ k).submatrix d.succAbove id).det‖ = 1 := by
  let A := (cycleIncidenceMatrix ℤ k).submatrix d.succAbove id
  have hdet := congrArg Matrix.det (incidenceMinor_mul_inverse d)
  change (A * inverseIncidenceMinor d).det = (1 : Matrix (Fin k) (Fin k) ℤ).det at hdet
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have hu : IsUnit A.det := IsUnit.of_mul_eq_one _ hdet
  obtain ⟨u, hu⟩ := hu
  have hmap : A.map (Int.castRingHom ℂ) = (cycleIncidenceMatrix ℂ k).submatrix d.succAbove id := by
    ext i j
    by_cases h : finRotate (k + 1) (d.succAbove i) = j.succ <;> by_cases h' : d.succAbove i = j.succ <;>
      simp [A, cycleIncidenceMatrix, h']
  rw [← hmap]
  change ‖((Int.castRingHom ℂ).mapMatrix A).det‖ = 1
  rw [← RingHom.map_det, ← hu]
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

end NHBandPoisson
