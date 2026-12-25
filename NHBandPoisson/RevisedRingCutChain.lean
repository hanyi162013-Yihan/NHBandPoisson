module

public import NHBandPoisson.RevisedRingChainComparison

/-! Apply the chain comparison to the actual two-edge forms. A cut
is made separately for each coefficient, so all block labels can still
occur as variables in the polynomial weights. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedOpen

namespace NHBandPoisson.RevisedRing

variable {I : Type*} {n : ℕ} {ρ : ℝ}

def Regular (B : Block) (ρ : ℝ) :=
  0 < B.a ∧ 0 ≤ B.c ∧ B.b^2 ≤ ρ^2 * (B.a * B.c)

private theorem entry_succ (B : Block) (k : Fin n) (i j : Fin (n+1)) :
    B.entry k.succ i.succ j.succ = B.entry k i j := by
  simp [Block.entry]

private theorem entry_zero_succ (B : Block) (k : Fin n) (i : Fin (n+2)) :
    B.entry k.succ 0 i = 0 ∧ B.entry k.succ i 0 = 0 := by
  simp [Block.entry, Ne.symm (Fin.succ_ne_zero _)]

theorem fullMatrix_extend (w : Fin (n+1) → MvPolynomial I ℝ) (B : Fin (n+1) → Block) :
    fullMatrix w B = extend (fullMatrix (w ∘ Fin.succ) (B ∘ Fin.succ))
      (C (B 0).a * w 0) (C (B 0).b * w 0) (C (B 0).c * w 0) := by
  ext i j
  rw [fullMatrix, Matrix.of_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp only [(entry_zero_succ _ _ _).1]
    simp [extend, border, Block.entry, mul_comm]
  · rename_i j
    simp only [(entry_zero_succ _ _ _).1]
    cases j using Fin.cases <;>
      simp [extend,border,atHead,Block.entry,Fin.succ_succ_ne_one,mul_comm]
  · rename_i i
    simp only [(entry_zero_succ _ _ _).2]
    cases i using Fin.cases <;>
      simp [extend,border,atHead,Block.entry,Fin.succ_succ_ne_one,mul_comm]
  · rename_i i j
    simp only [entry_succ, extend, border, atHead, Matrix.of_apply, Fin.cons_succ, headBump,
      Matrix.add_apply, vecMulVec_apply, fullMatrix, Function.comp_apply]
    rw [add_comm]
    congr 1
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Block.entry, Fin.succ_succ_ne_one,mul_comm]

theorem fullMatrix_matched (w : Fin n → MvPolynomial I ℝ) (B : Fin n → Block)
    (hw : ∀ i, Nonneg (w i)) (hb : ∀ i, Regular (B i) ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Matched (fullMatrix w (Block.zForm ∘ B)) (fullMatrix w B) ρ := by
  induction n with
  | zero =>
    have he (D : Fin 0 → Block) : fullMatrix w D = 0 := by ext; simp [fullMatrix]
    rw [he, he]
    exact Matched.one hρ
  | succ n ih =>
    have h := ih (w ∘ Fin.succ) (B ∘ Fin.succ) (fun _ ↦ hw _) (fun _ ↦ hb _)
    obtain ⟨ha,hc,hb₀⟩ := hb 0
    let a := (B 0).a
    let b := (B 0).b
    let c := (B 0).c
    have ha' : 0 < a := ha
    have hr : a * (b/a)^2 ≤ ρ^2 * c := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      unfold a b c
      linarith only [mul_le_mul_of_nonneg_left hb₀ ha.le]
    have he : (-|b|/a)^2 = (b/a)^2 := by rw [div_pow, neg_sq, sq_abs, div_pow]
    have hstep := h.step hρ hρ' (hw 0) ha.le hc (he.symm ▸ hr : a * (-|b|/a)^2 ≤ ρ^2*c) he
    rw [fullMatrix_extend, fullMatrix_extend]
    unfold chainExtend at hstep
    rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne'] at hstep
    exact hstep

theorem cutChain_compare (w : Fin n → MvPolynomial I ℝ) (B : Fin n → Block)
    (hw : ∀ i, Nonneg (w i)) (hb : ∀ i, Regular (B i) ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Le (constrainedDet (fullMatrix w (Block.zForm ∘ B)))
      (C (chainPrice ρ) * constrainedDet (fullMatrix w B)) :=
  (fullMatrix_matched w B hw hb hρ hρ').bound hρ hρ'

end NHBandPoisson.RevisedRing
