module

public import NHBandPoisson.RealPolynomialOrthogonalMoment
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Adding the next monic orthogonal polynomial to the monomial family
splits its squared moment off from the Gram determinant. -/

@[expose] public noncomputable section

open Function Matrix Polynomial

namespace NHBandPoisson

def realPolynomialMomentGram {ι : Type*} (j : ι → ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) : Matrix ι ι ℝ :=
  fun i k ↦ L (X^(j i+j k))

def leadingPolynomialMomentIndex (d : ℕ) : Fin d ⊕ Unit → ℕ :=
  Sum.elim Fin.val (fun _ ↦ d)

private theorem moment_ofFn_mul_X_pow (L : ℝ[X] →ₗ[ℝ] ℝ) {d : ℕ} (c : Fin d → ℝ) (j : ℕ) :
    L ((Polynomial.ofFn d c)*X^j) = ∑ i : Fin d, c i*L (X^(i.val+j)) := by
  rw [Polynomial.ofFn_eq_sum_monomial,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,smul_mul_assoc,map_smul,smul_eq_mul,← pow_add]

theorem determinant_realPolynomialMomentGram_ne_zero (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p*p)) (d : ℕ) :
    (realPolynomialMomentGram (Fin.val : Fin d → ℕ) L).det ≠ 0 := by
  let A := realPolynomialMomentGram (Fin.val : Fin d → ℕ) L
  have he : A.mulVec = polynomialGramMomentMap L d := by
    funext c i
    rw [polynomialGramMomentMap_apply,moment_ofFn_mul_X_pow]
    change (∑ j : Fin d, L (X^(i.val+j.val))*c j) = _
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm,mul_comm]
  have hi : Function.Injective A.mulVec := by rw [he]; exact polynomialGramMomentMap_injective L hL d
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hi))

private theorem determinant_momentGramWithLeadingTerm_eq (L : ℝ[X] →ₗ[ℝ] ℝ) {p : ℝ[X]} {d : ℕ}
    (hd : 0 < d) (hp : IsMonicOfDegree p d)
    (hP : ∀ q : ℝ[X], q.degree < d → L (p*q) = 0) :
    (realPolynomialMomentGram (leadingPolynomialMomentIndex d) L).det =
      (realPolynomialMomentGram (Fin.val : Fin d → ℕ) L).det*L (p*p) := by
  let q : ℝ[X] := p-X^d
  let c := Polynomial.toFn d q
  have hq : q.natDegree < d := hp.natDegree_sub_X_pow hd.ne'
  have hqd : q.degree < d := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq)
  have hc : Polynomial.ofFn d c = q := Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hq
  let A := realPolynomialMomentGram (Fin.val : Fin d → ℕ) L
  let B : Matrix (Fin d) Unit ℝ := fun i _ ↦ L (X^(i.val+d))
  let C : Matrix Unit (Fin d) ℝ := fun _ i ↦ L (X^(d+i.val))
  let D : Matrix Unit Unit ℝ := fun _ _ ↦ L (X^(d+d))
  let T : Matrix Unit (Fin d) ℝ := fun _ i ↦ c i
  let F : Matrix Unit Unit ℝ := fun _ _ ↦ L (p*p)
  have hLeft : T*A+C = 0 := by
    ext x i
    change (∑ j : Fin d, c j*L (X^(j.val+i.val)))+L (X^(d+i.val)) = 0
    rw [← moment_ofFn_mul_X_pow,hc,pow_add,← map_add,← add_mul]
    have he : q+X^d = p := sub_add_cancel _ _
    rw [he]
    exact hP (X^(i:ℕ)) (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr i.is_lt)
  have hRight : T*B+D = F := by
    ext x y
    change (∑ j : Fin d, c j*L (X^(j.val+d)))+L (X^(d+d)) = L (p*p)
    rw [← moment_ofFn_mul_X_pow,hc,pow_add,← map_add,← add_mul,sub_add_cancel]
    have he : L (p*p) = L (p*X^d)+L (p*q) := by
      rw [← map_add,← mul_add]
      congr 1
      unfold q
      ring
    rw [he,hP q hqd,add_zero]
  let U : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ := Matrix.fromBlocks 1 0 T 1
  have hU : U.det = 1 := by
    unfold U
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,mul_one]
  have hGram : realPolynomialMomentGram (leadingPolynomialMomentIndex d) L = Matrix.fromBlocks A B C D := by
    ext (i | i) (j | j) <;> rfl
  have hMul : U*realPolynomialMomentGram (leadingPolynomialMomentIndex d) L = Matrix.fromBlocks A B 0 F := by
    unfold U
    rw [hGram,Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.zero_mul,add_zero,hLeft,hRight]
  have h := congrArg Matrix.det hMul
  rw [Matrix.det_mul,hU,one_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique F] at h
  exact h

theorem determinant_momentGramWithLeadingTerm_eq_mul_square (L : ℝ[X] →ₗ[ℝ] ℝ) {p : ℝ[X]} {d : ℕ}
    (hd : 0 < d) (hp : p.Monic) (hpD : p.natDegree = d)
    (hP : ∀ q : ℝ[X], q.degree < d → L (p*q) = 0) :
    (realPolynomialMomentGram (leadingPolynomialMomentIndex d) L).det =
      (realPolynomialMomentGram (Fin.val : Fin d → ℕ) L).det*L (p*p) :=
  determinant_momentGramWithLeadingTerm_eq L hd ⟨hpD,hp⟩ hP

end NHBandPoisson
