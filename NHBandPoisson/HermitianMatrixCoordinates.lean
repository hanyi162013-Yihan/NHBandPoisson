module

public import NHBandPoisson.SchurFlagSpectralCoordinateSplit

/-! Diagonal real and strict upper complex coordinates for Hermitian matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

abbrev HermitianMatrixCoordinates (n : ℕ) :=
  (Fin n → ℝ) × (FlagLowerEntry n → ℂ)

def hermitianMatrixReadout {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    HermitianMatrixCoordinates n :=
  (fun i ↦ (A i i).re,fun p ↦ A p.1 p.2.val)

def hermitianMatrixOfCoordinates {n : ℕ} (x : HermitianMatrixCoordinates n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (x.1 i : ℂ)
    else if h : i < j then x.2 ⟨i,j,h⟩
    else if h : j < i then conj (x.2 ⟨j,i,h⟩)
    else 0

@[simp] theorem hermitianMatrixOfCoordinates_diag {n : ℕ} (x : HermitianMatrixCoordinates n)
    (i : Fin n) : hermitianMatrixOfCoordinates x i i = (x.1 i : ℂ) := by
  simp [hermitianMatrixOfCoordinates]

theorem hermitianMatrixOfCoordinates_above {n : ℕ} (x : HermitianMatrixCoordinates n)
    {i j : Fin n} (h : i < j) : hermitianMatrixOfCoordinates x i j = x.2 ⟨i,j,h⟩ := by
  simp [hermitianMatrixOfCoordinates,h.ne,h]

theorem hermitianMatrixOfCoordinates_below {n : ℕ} (x : HermitianMatrixCoordinates n)
    {i j : Fin n} (h : j < i) :
    hermitianMatrixOfCoordinates x i j = conj (x.2 ⟨j,i,h⟩) := by
  simp [hermitianMatrixOfCoordinates,h.ne',not_lt_of_ge h.le,h]

theorem isHermitian_hermitianMatrixOfCoordinates {n : ℕ} (x : HermitianMatrixCoordinates n) :
    (hermitianMatrixOfCoordinates x).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply,Complex.star_def]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hermitianMatrixOfCoordinates_below x h,hermitianMatrixOfCoordinates_above x h,Complex.conj_conj]
  · simp
  · rw [hermitianMatrixOfCoordinates_above x h,hermitianMatrixOfCoordinates_below x h]

theorem hermitianMatrixReadout_ofCoordinates {n : ℕ} (x : HermitianMatrixCoordinates n) :
    hermitianMatrixReadout (hermitianMatrixOfCoordinates x) = x := by
  apply Prod.ext
  · funext i
    simp [hermitianMatrixReadout]
  · funext p
    exact hermitianMatrixOfCoordinates_above x p.2.property

theorem hermitianMatrixOfCoordinates_readout {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) : hermitianMatrixOfCoordinates (hermitianMatrixReadout A) = A := by
  ext i j
  have h := congrArg (fun M : Matrix _ _ ℂ ↦ M i j) hA.eq
  change conj (A j i) = A i j at h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hermitianMatrixOfCoordinates_above (hermitianMatrixReadout A) hij
  · rw [hermitianMatrixOfCoordinates_diag]
    change (((A i i).re : ℝ) : ℂ) = A i i
    apply Complex.ext (Complex.ofReal_re _)
    have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    change 0 = (A i i).im
    linarith only [hi]
  · rw [hermitianMatrixOfCoordinates_below (hermitianMatrixReadout A) hij]
    exact h

theorem continuous_hermitianMatrixReadout (n : ℕ) :
    Continuous (hermitianMatrixReadout (n := n)) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))
  · apply continuous_pi
    intro p
    exact (continuous_apply p.2.val).comp (continuous_apply p.1)

theorem continuous_hermitianMatrixOfCoordinates (n : ℕ) :
    Continuous (hermitianMatrixOfCoordinates (n := n)) := by
  apply continuous_matrix
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp_rw [hermitianMatrixOfCoordinates_above _ h]
    exact (continuous_apply (⟨i,j,h⟩ : FlagLowerEntry n)).comp continuous_snd
  · simp_rw [hermitianMatrixOfCoordinates_diag]
    exact Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
  · simp_rw [hermitianMatrixOfCoordinates_below _ h]
    exact Complex.continuous_conj.comp ((continuous_apply (⟨j,i,h⟩ : FlagLowerEntry n)).comp continuous_snd)

theorem hermitianMatrixReadout_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    hermitianMatrixReadout (A+B) = hermitianMatrixReadout A + hermitianMatrixReadout B := by
  apply Prod.ext
  · funext i
    exact Complex.add_re _ _
  · rfl

end NHBandPoisson
