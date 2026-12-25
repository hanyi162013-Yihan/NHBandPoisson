module

public import NHBandPoisson.RevisedOpenForms

/-! Bordered determinant identities for the two insertions in (C.6).
We first work over any commutative ring, so the spectral factors may be
complex conjugates or the real pair q and 1. -/

@[expose] public noncomputable section

open Matrix MvPolynomial
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Index zero is the extra spectral variable. -/
def border (K : Matrix (Fin n) (Fin n) R) (a : R) (u v : Fin n → R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of (Fin.cons (Fin.cons a u) (fun i ↦ Fin.cons (v i) (K i)))

omit [CommRing R] in
theorem border_delete (K : Matrix (Fin n) (Fin n) R) (a : R) (u v : Fin n → R) :
    (border K a u v).submatrix Fin.succ Fin.succ = K := by
  ext i j
  simp [border]

theorem border_det (K : Matrix (Fin n) (Fin n) R) (a : R) (u v : Fin n → R) :
    (border K a u v).det = a * K.det -
      ∑ i, ∑ j, u i * v j * K.adjugate i j := by
  have hz : (0 : Fin (n+1)).succAbove = Fin.succ := funext Fin.zero_succAbove
  rw [Matrix.det_eq_sum_mul_adjugate_col _ 0, Fin.sum_univ_succ, adj_diag, hz, border_delete]
  have h (j : Fin n) : (border K a u v).adjugate 0 j.succ =
      ∑ i, (-u i) * K.adjugate i j := by
    have he := adj_step (border K a u v) 0 j
    rw [hz, border_delete] at he
    simpa [border] using he
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i ↦ border K a u v j.succ 0 * (-u i * K.adjugate i j))]
  simp only [border, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, sub_eq_add_neg,
    Finset.sum_neg_distrib, neg_mul, mul_neg, mul_assoc]
  simp_rw [mul_left_comm (v _) (u _)]

def quadraticAdj (K : Matrix (Fin n) (Fin n) R) (g : Fin n → R) :=
  ∑ i, ∑ j, g i * g j * K.adjugate i j

theorem border_mixed (K : Matrix (Fin n) (Fin n) R) (a b c : R) (g : Fin n → R) :
    (border K a (fun i ↦ -b * g i) (fun i ↦ -c * g i)).det =
      a * K.det - (b*c) * quadraticAdj K g := by
  rw [border_det]
  simp only [quadraticAdj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem border_mark (K : Matrix (Fin n) (Fin n) R) (a : R) :
    (border K a 0 0).det = a * K.det := by
  simp [border_det]

variable {I : Type*}

def spectralDiagonal (A : Finset (Fin (n+1))) (w : Fin (n+1) → MvPolynomial I ℝ)
    (b : Fin (n+1) → ℝ) := ∑ i ∈ A, C (b i) * w i

/-- The two endpoint monomials in (C.6), with inactive multipliers removed. -/
def mixedEntry (A : Finset (Fin (n+1))) (μ b : Fin (n+1) → ℝ) (e : Fin n) :
    MvPolynomial (Fin (n+1)) ℝ :=
  C (μ e.succ * b e.castSucc) * cut A X e.castSucc -
    C (μ e.castSucc * b e.succ) * cut A X e.succ

/-- A real bordered pencil, with q absorbed into one of the two mixed columns. -/
def spectralPencil (K : Matrix (Fin n) (Fin n) (MvPolynomial I ℝ))
    (A : Finset (Fin (n+1))) (w : Fin (n+1) → MvPolynomial I ℝ)
    (b : Fin (n+1) → ℝ) (q : ℝ) (g : Fin n → MvPolynomial I ℝ) :=
  border K (spectralDiagonal A w b) (fun i ↦ -C q * g i) (fun i ↦ -1 * g i)

theorem det_spectralPencil (K : Matrix (Fin n) (Fin n) (MvPolynomial I ℝ))
    (A : Finset (Fin (n+1))) (w : Fin (n+1) → MvPolynomial I ℝ)
    (b : Fin (n+1) → ℝ) (q : ℝ) (g : Fin n → MvPolynomial I ℝ) :
    (spectralPencil K A w b q g).det =
      (∑ i ∈ A, C (b i) * (border K (w i) 0 0).det) - C q * quadraticAdj K g := by
  rw [spectralPencil, border_mixed, mul_one]
  simp only [spectralDiagonal, Finset.sum_mul, border_mark, mul_assoc]

end NHBandPoisson.RevisedOpen
