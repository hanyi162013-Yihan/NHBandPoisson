module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Interpolation for bounded-degree complex polynomials with vector
coefficients, for the phase multiplier in Appendix E. -/

@[expose] public section

open scoped BigOperators Polynomial

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def vectorPolynomialEval {D : ℕ} (a : Fin (D+1) → E) (z : ℂ) : E :=
  ∑ k, (z^k.val) • a k

theorem vectorPolynomialEval_eq_lagrange {D : ℕ} (a : Fin (D+1) → E)
    (w : Fin (D+1) → ℂ) (hw : Function.Injective w) (z : ℂ) :
    vectorPolynomialEval a z =
      ∑ j, (Lagrange.basis Finset.univ w j).eval z • vectorPolynomialEval a (w j) := by
  have hMono (k : Fin (D+1)) :
      z^k.val = ∑ j, (Lagrange.basis Finset.univ w j).eval z * (w j)^k.val := by
    let P : ℂ[X] := Polynomial.X^k.val
    have hD : P.degree < (Finset.univ : Finset (Fin (D+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      have hNat : P.natDegree < D+1 := by
        rw [show P.natDegree=k.val by simp [P]]
        exact k.isLt
      exact P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hNat)
    have h := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hw.injOn hD)
    simp only [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      Polynomial.eval_C,P,Polynomial.eval_pow,Polynomial.eval_X] at h
    exact h.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  simp only [vectorPolynomialEval,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [hMono k,Finset.sum_smul]

private theorem norm_lagrangeBasis_eval_le {D : ℕ} (w : Fin (D+1) → ℂ)
    (hw : ∀ i, ‖w i‖≤2) {s : ℝ} (hs : 0<s)
    (hsep : ∀ i j, i≠j → s≤‖w i-w j‖)
    (z : ℂ) (hz : ‖z‖≤2) (i : Fin (D+1)) :
    ‖(Lagrange.basis Finset.univ w i).eval z‖≤(4/s)^D := by
  rw [Lagrange.basis,Polynomial.eval_prod,norm_prod]
  calc
    _ ≤ ∏ j ∈ Finset.univ.erase i, (4/s) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      have hn : ‖z-w j‖≤4 := (norm_sub_le z (w j)).trans (by linarith only [hz,hw j])
      have hFrac : ‖z-w j‖/‖w i-w j‖ ≤ 4/s :=
        (div_le_div_of_nonneg_right hn (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (by norm_num) hs (hsep i j hji.symm))
      rw [Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
        Polynomial.eval_X,norm_mul,norm_inv,← div_eq_inv_mul]
      simpa only [Polynomial.eval_C] using hFrac
    _ = (4/s)^D := by simp [div_pow]

theorem norm_vectorPolynomialEval_le_of_separated {D : ℕ} (a : Fin (D+1) → E)
    (w : Fin (D+1) → ℂ) (hw : ∀ i, ‖w i‖≤2) {s : ℝ} (hs : 0<s)
    (hsep : ∀ i j, i≠j → s≤‖w i-w j‖)
    (z : ℂ) (hz : ‖z‖≤2) :
    ‖vectorPolynomialEval a z‖≤(4/s)^D*∑ i, ‖vectorPolynomialEval a (w i)‖ := by
  have hinj : Function.Injective w := by
    intro i j h
    by_contra! hne
    have hh := hsep i j hne
    rw [h,sub_self,norm_zero] at hh
    exact (not_le_of_gt hs) hh
  rw [vectorPolynomialEval_eq_lagrange a w hinj,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_lagrangeBasis_eval_le w hw hs hsep z hz i) (norm_nonneg _)

end NHBandPoisson
