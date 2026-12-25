module

public import NHBandPoisson.RevisedOpenBarrier

/-! Assemble the two-edge forms and the corresponding Z matrix. At a
physical end we delete the exterior edge, retaining the diagonal of the
remaining edge. -/

@[expose] public noncomputable section

open Matrix MvPolynomial
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {I : Type*}

def Block.zForm (B : Block) : Block := ⟨B.a, -|B.b|, B.c⟩

def Block.entry (B : Block) (k : Fin n) (i j : Fin (n+1)) : ℝ :=
  if i = k.castSucc then
    (if j = k.castSucc then B.a else 0) + (if j = k.succ then B.b else 0)
  else if i = k.succ then
    (if j = k.castSucc then B.b else 0) + (if j = k.succ then B.c else 0)
  else 0

theorem Block.entry_off (B : Block) (k : Fin n) (i j : Fin (n+1)) (hij : i ≠ j) :
    0 ≤ - B.zForm.entry k i j := by
  unfold entry zForm
  have h : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
  split_ifs <;> first | (exfalso; grind) | simp

theorem Block.row (B : Block) (k : Fin n) (i : Fin (n+1)) (d : Fin (n+1) → ℝ) :
    ∑ j, B.zForm.entry k i j * d j =
      if i = k.castSucc then B.a * d k.castSucc - |B.b| * d k.succ
      else if i = k.succ then B.c * d k.succ - |B.b| * d k.castSucc else 0 := by
  by_cases hi : i = k.castSucc
  · simp [entry, zForm, hi, add_mul, ite_mul, Finset.sum_add_distrib, sub_eq_add_neg]
  by_cases hi' : i = k.succ
  · simp [entry, zForm, ite_eq_right hi, ite_eq_left hi', add_mul, ite_mul,
      Finset.sum_add_distrib, sub_eq_add_neg, add_comm]
  · simp [entry, hi, hi']

def fullMatrix (w : Fin n → MvPolynomial I ℝ) (B : Fin n → Block) :
    Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial I ℝ) :=
  Matrix.of fun i j ↦ ∑ k, w k * C ((B k).entry k i j)

def edgeMatrix (w : Fin (n+1) → MvPolynomial I ℝ) (B : Fin (n+1) → Block) :
    Matrix (Fin n) (Fin n) (MvPolynomial I ℝ) :=
  (fullMatrix w B).submatrix Fin.succ Fin.succ |>.submatrix Fin.castSucc Fin.castSucc

def center (e : Fin n) : Fin (n+2) := e.succ.castSucc

theorem center_inj : Function.Injective (center (n := n)) := by
  intro i j hij
  simpa [center, Fin.ext_iff] using hij

theorem edgeMatrix_eq (w : Fin (n+1) → MvPolynomial I ℝ) (B : Fin (n+1) → Block) :
    edgeMatrix w B = (fullMatrix w B).submatrix center center := by
  rfl

def cut (A : Finset (Fin n)) (w : Fin n → MvPolynomial I ℝ) (k : Fin n) :=
  if k ∈ A then w k else 0

def fullWeight (A : Finset (Fin n)) (w : Fin n → MvPolynomial I ℝ) (i : Fin (n+1)) :=
  ∑ k, if i = k.castSucc ∨ i = k.succ then cut A w k else 0

def edgeWeight (A : Finset (Fin (n+1))) (w : Fin (n+1) → MvPolynomial I ℝ) (e : Fin n) :=
  cut A w e.castSucc + cut A w e.succ

theorem fullWeight_center (A : Finset (Fin (n+1))) (w : Fin (n+1) → MvPolynomial I ℝ)
    (e : Fin n) : fullWeight A w (center e) = edgeWeight A w e := by
  have h (k : Fin (n+1)) :
      (if center e = k.castSucc ∨ center e = k.succ then cut A w k else 0) =
        (if e.castSucc = k then cut A w k else 0) +
        (if e.succ = k then cut A w k else 0) := by
    unfold center
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | (exfalso; omega) | simp
  simp only [fullWeight, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    edgeWeight]

theorem cut_nonneg (A : Finset (Fin n)) {w : Fin n → MvPolynomial I ℝ}
    (hw : ∀ i, Nonneg (w i)) (k : Fin n) : Nonneg (cut A w k) := by
  unfold cut
  split <;> first | exact hw k | exact ColumnPoly.Nonneg.zero

theorem fullWeight_nonneg (A : Finset (Fin n)) {w : Fin n → MvPolynomial I ℝ}
    (hw : ∀ i, Nonneg (w i)) (i : Fin (n+1)) : Nonneg (fullWeight A w i) := by
  apply Nonneg.sum
  intro k _
  split <;> first | exact cut_nonneg A hw k | exact ColumnPoly.Nonneg.zero

theorem edgeWeight_nonneg (A : Finset (Fin (n+1))) {w : Fin (n+1) → MvPolynomial I ℝ}
    (hw : ∀ i, Nonneg (w i)) (i : Fin n) : Nonneg (edgeWeight A w i) :=
  (cut_nonneg A hw _).add (cut_nonneg A hw _)

theorem fullMatrix_row (w : Fin n → MvPolynomial I ℝ) (B : Fin n → Block)
    (i : Fin (n+1)) (d : Fin (n+1) → ℝ) :
    ∑ j, fullMatrix w B i j * C (d j) =
      ∑ k, w k * C (∑ j, (B k).entry k i j * d j) := by
  simp only [fullMatrix, Matrix.of_apply, Finset.sum_mul, map_sum, map_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Weighted row bound on the extended path. -/
theorem fullMatrix_barrier {w : Fin n → MvPolynomial I ℝ} (hw : ∀ i, Nonneg (w i))
    {B : Fin n → Block} {A : Finset (Fin n)} (hA : Interval A)
    (hp : ∀ i, (B i).positive) {ρ : ℝ} (hρ : 0 < ρ)
    (hdom : ∀ i ∈ A, (B i).dominant ρ) :
    let M := fullMatrix w (Block.zForm ∘ B)
    ∃ d : Fin (n+1) → ℝ, HasBarrier M d ∧
      (∀ k ∈ A, d k.castSucc = 1 ∧ d k.succ = 1) ∧
      ∀ i, Le (fullWeight A w i * C ρ) (∑ j, M i j * C (d j)) := by
  obtain ⟨d,hd,ha,hb⟩ := path_barrier B hA hp
  let M := fullMatrix w (Block.zForm ∘ B)
  have hr (i) : Le (fullWeight A w i * C ρ) (∑ j, M i j * C (d j)) := by
    unfold M fullWeight
    rw [Finset.sum_mul, fullMatrix_row]
    apply Le.sum
    intro k _
    rw [Function.comp_apply, Block.row]
    by_cases hk : k ∈ A
    · obtain ⟨h₁,h₂⟩ := ha k hk
      obtain ⟨h₃,h₄⟩ := hdom k hk
      simp only [h₁,h₂,mul_one,cut,ite_eq_left hk]
      by_cases hi : i = k.castSucc
      · simp only [hi, true_or, ite_true]
        apply Le.mul_left _ (hw k)
        apply Le.of_sub
        rw [← map_sub]
        exact Nonneg.const (sub_nonneg.mpr h₃)
      by_cases hj : i = k.succ
      · simp only [hj, or_true, ite_true, ite_eq_right (show k.succ ≠ k.castSucc by simp [Fin.ext_iff])]
        apply Le.mul_left _ (hw k)
        apply Le.of_sub
        rw [← map_sub]
        exact Nonneg.const (sub_nonneg.mpr h₄)
      · simp only [hi,hj,or_self,ite_false,map_zero,mul_zero,zero_mul]
        exact Le.refl _
    · obtain ⟨h₁,h₂⟩ := hb k hk
      simp only [cut, ite_eq_right hk, ite_self, zero_mul]
      apply Le.of_sub
      rw [sub_zero]
      apply (hw k).mul
      apply Nonneg.const
      split_ifs <;> first | exact sub_nonneg.mpr h₁ | exact sub_nonneg.mpr h₂ | exact le_rfl
  refine ⟨d,⟨hd,?_,?_⟩,ha,hr⟩
  · intro i j hij
    simp only [fullMatrix, Matrix.of_apply, ← Finset.sum_neg_distrib, Function.comp_apply]
    apply Nonneg.sum
    intro k _
    rw [← mul_neg, ← map_neg]
    exact (hw k).mul (Nonneg.const ((B k).entry_off k i j hij))
  · intro i
    exact ((fullWeight_nonneg A hw i).mul (Nonneg.const hρ.le)).mono (hr i)

end NHBandPoisson.RevisedOpen
