module

public import NHBandPoisson.RevisedRingMatrix
public import NHBandPoisson.RevisedRingCofactor

/-! Uniform diagonal dominance on regular blocks implies both bounds on
the row sums and the local correlation bound of Appendix C.6. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {I : Type*} {n : ℕ} [NeZero n] {B : Fin n → Block} {c D : ℝ}

structure Margins (P : Block) (c D : ℝ) : Prop where
  lower : P.dominant c
  upper : P.a ≤ D ∧ P.c ≤ D

theorem Margins.regular {P : Block} (h : Margins P c D) (hc : 0 < c) (hD : 0 < D) :
    Regular P (D/(D+c)) := by
  obtain ⟨⟨ha,hb⟩,⟨ha',hb'⟩⟩ := h
  have ha₀ : 0 < P.a := by linarith [abs_nonneg P.b]
  have hb₀ : 0 < P.c := by linarith [abs_nonneg P.b]
  have h₀ : |P.b| ≤ D := by linarith
  have hr {x : ℝ} (h : c ≤ x - |P.b|) : |P.b| ≤ D/(D+c)*x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₀ hc.le, mul_le_mul_of_nonneg_left h hD.le]
  refine ⟨ha₀,hb₀.le,?_⟩
  rw [← sq_abs, sq, sq, mul_mul_mul_comm]
  exact mul_le_mul (hr ha) (hr hb) (abs_nonneg _) (by positivity)

theorem pred_ne (hn : 1 < n) (k : Fin n) : k-1 ≠ k := by
  intro he
  have h : (1 : Fin n) = 0 := sub_eq_self.mp he
  have h' := congrArg Fin.val h
  rw [Fin.val_one',Nat.mod_eq_of_lt hn, Fin.val_zero] at h'
  contradiction

theorem entry_symm (hn : 1 < n) (P : Block) (k i j : Fin n) :
    entry P k i j = entry P k j i := by
  have h := pred_ne hn k
  unfold entry
  split_ifs <;> grind

theorem entry_off (P : Block) (k i j : Fin n) (hij : i ≠ j) :
    |entry P k i j| = -entry P.zForm k i j := by
  unfold entry Block.zForm
  split_ifs <;> first | (exfalso; grind) | simp

theorem entry_row (hn : 1 < n) (P : Block) (k i : Fin n) :
    ∑ j, entry P.zForm k i j =
      (if i+1 = k then P.a - |P.b| else 0) + (if i=k then P.c - |P.b| else 0) := by
  simp only [← eq_sub_iff_add_eq]
  by_cases h₁ : i=k-1
  · simp [entry,Block.zForm,h₁,hn.ne',sum_add_distrib,sub_eq_add_neg]
  by_cases h₂ : i=k
  · simp [entry,Block.zForm,h₂,hn.ne',sum_add_distrib,sub_eq_add_neg,add_comm]
  · simp [entry,h₁,h₂]

theorem ringMatrix_symm (hn : 1 < n) (w : Fin n → MvPolynomial I ℝ) (B : Fin n → Block) :
    (ringMatrix w B).IsSymm := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply,ringMatrix,Matrix.of_apply]
  exact sum_congr rfl fun k _ ↦ by rw [entry_symm hn _ _ j i]

theorem ringMatrix_off {w : Fin n → MvPolynomial I ℝ} (hw : ∀ i, Nonneg (w i)) (B : Fin n → Block)
    (i j : Fin n) (hij : i ≠ j) :
    AbsLe (-ringMatrix w B i j) (-ringMatrix w (Block.zForm ∘ B) i j) := by
  simp only [ringMatrix,Matrix.of_apply,Function.comp_apply,← sum_neg_distrib,← mul_neg]
  refine AbsLe.sum fun k _ ↦ (AbsLe.of_nonneg (hw k)).mul ?_
  intro d
  classical
  rw [← map_neg, ← map_neg, coeff_C,coeff_C]
  split
  · simp [entry_off _ _ _ _ hij]
  · simp

theorem ringMatrix_row (hn : 1 < n) (w : Fin n → MvPolynomial I ℝ) (B : Fin n → Block)
    (i : Fin n) :
    rowVar (ringMatrix w (Block.zForm ∘ B)) i =
      C ((B i).c - |(B i).b|) * w i +
        C ((B (i+1)).a - |(B (i+1)).b|) * w (i+1) := by
  unfold rowVar ringMatrix
  simp only [Matrix.of_apply,Function.comp_apply]
  rw [sum_comm]
  simp_rw [← mul_sum, ← map_sum, entry_row hn]
  simp [map_add,mul_add,apply_ite C, mul_ite,sum_add_distrib,mul_comm,add_comm]

variable {S : Fin n → ℝ}

omit [NeZero n] in
theorem weightedVar_pos (hS : ∀ i, 0 ≤ S i) (i : Fin n) : Nonneg (weightedVar S i) :=
  (ColumnPoly.Nonneg.const (hS i)).mul (ColumnPoly.Nonneg.var i)

theorem edgeVar_pos (hS : ∀ i, 0 ≤ S i) (i : Fin n) : Nonneg (edgeVar S i) :=
  (weightedVar_pos hS _).add (weightedVar_pos hS _)

theorem ringMatrix_rows (hn : 1 < n) (hS : ∀ i, 0 ≤ S i) (hB : ∀ i, Margins (B i) c D)
    (i : Fin n) :
    let M := ringMatrix (weightedVar S) (Block.zForm ∘ B)
    Le (C c * edgeVar S i) (rowVar M i) ∧ Le (rowVar M i) (C D * edgeVar S i) := by
  dsimp only
  rw [ringMatrix_row hn,edgeVar,mul_add,mul_add (C D)]
  refine ⟨(Le.real_mul (hB i).lower.2 (weightedVar_pos hS i)).add
    (Le.real_mul (hB _).lower.1 (weightedVar_pos hS _)),?_⟩
  exact (Le.real_mul ((sub_le_self _ (abs_nonneg _)).trans (hB i).upper.2)
    (weightedVar_pos hS i)).add (Le.real_mul
      ((sub_le_self _ (abs_nonneg _)).trans (hB (i+1)).upper.1) (weightedVar_pos hS _))

theorem ringMatrix_barrier (hn : 1 < n) (hc : 0 ≤ c) (hS : ∀ i, 0 ≤ S i)
    (hB : ∀ i, Margins (B i) c D) :
    HasBarrier (ringMatrix (weightedVar S) (Block.zForm ∘ B)) (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ one_pos, fun i j hij d ↦ ?_, fun i ↦ ?_⟩
  · exact (abs_nonneg _).trans (ringMatrix_off (weightedVar_pos hS) B i j hij d)
  · simpa [rowVar] using ((ColumnPoly.Nonneg.const hc).mul (edgeVar_pos hS i)).mono
      (ringMatrix_rows hn hS hB i).1

theorem edgeVar_sum (S : Fin n → ℝ) :
    (∑ i, edgeVar S i) = C (2:ℝ) * ∑ i, weightedVar S i := by
  rw [map_ofNat, two_mul]
  simp only [edgeVar,sum_add_distrib]
  exact congrArg ((∑ i, weightedVar S i) + ·)
    (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (weightedVar S))

end NHBandPoisson.RevisedRing
