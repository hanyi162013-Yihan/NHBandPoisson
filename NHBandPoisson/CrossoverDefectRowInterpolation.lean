module

public import NHBandPoisson.CrossoverBorderedDeterminantGrade

/-! An affine parameter for each damaged row allows a determinant
bound on small circles to be evaluated at the actual row changes. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

private theorem norm_affine_at_one_le {a b : ℂ} {r M : ℝ} (hr : 0<r)
    (hPlus : ‖a+(r:ℂ)*b‖≤M) (hMinus : ‖a+(-(r:ℂ))*b‖≤M) :
    ‖a+b‖≤M*(1+r⁻¹) := by
  let P := a+(r:ℂ)*b
  let Q := a+(-(r:ℂ))*b
  have hCast : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hA : a=(P+Q)/2 := by unfold P Q; ring
  have hB : b=(P-Q)/(2*(r:ℂ)) := by
    unfold P Q
    field_simp [hCast]
    ring
  have hAn : ‖a‖≤M := by
    rw [hA,norm_div,Complex.norm_ofNat]
    refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_
    exact (norm_add_le _ _).trans (by linarith only [hPlus,hMinus])
  have hBn : ‖b‖≤M/r := by
    rw [hB,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg hr.le]
    refine (div_le_div_iff₀ (mul_pos two_pos hr) hr).mpr ?_
    have h := (norm_sub_le P Q).trans (add_le_add hPlus hMinus)
    exact (mul_le_mul_of_nonneg_right h hr.le).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hAn hBn).trans_eq (by rw [div_eq_mul_inv]; ring))

theorem norm_separately_affine_le_prod {I : Type*} [DecidableEq I]
    (f : (I→ℂ)→ℂ)
    (hAffine : ∀ i (v : I→ℂ), ∃ a b : ℂ, ∀ z, f (Function.update v i z)=a+z*b)
    (S : Finset I) (r : I→ℝ) (hr : ∀ i, 0<r i)
    {M : ℝ} (v : I→ℂ) (hv : ∀ i∈S, v i=1)
    (hCircle : ∀ w, (∀ i∈S, ‖w i‖=r i) → (∀ i∉S,w i=v i) → ‖f w‖≤M) :
    ‖f v‖≤M*(∏ i∈S, (1+(r i)⁻¹)) := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    simpa only [Finset.prod_empty,mul_one] using
      hCircle v (by simp) (fun _ _ ↦ rfl)
  | @insert i S hi ih =>
    have hStep (z : ℂ) (hz : ‖z‖=r i) :
        ‖f (Function.update v i z)‖≤M*(∏ j∈S, (1+(r j)⁻¹)) := by
      apply ih (Function.update v i z)
      · intro j hj
        have hji : j≠i := fun he ↦ hi (he ▸ hj)
        rw [Function.update_of_ne hji]
        exact hv j (Finset.mem_insert_of_mem hj)
      · intro w hw hAgree
        apply hCircle w
        · intro j hj
          rcases Finset.mem_insert.mp hj with he|hj'
          · subst j
            rw [hAgree i hi,Function.update_self]
            exact hz
          · exact hw j hj'
        · intro j hj
          have hji : j≠i := fun he ↦ hj (he ▸ Finset.mem_insert_self _ _)
          rw [hAgree j (fun hh ↦ hj (Finset.mem_insert_of_mem hh)),Function.update_of_ne hji]
    obtain ⟨a,b,hab⟩ := hAffine i v
    have hEval : f v=a+b := by
      have hUpdate : Function.update v i 1=v := by
        rw [← hv i (Finset.mem_insert_self _ _),Function.update_eq_self]
      simpa only [hUpdate,one_mul] using hab 1
    have hPlus := hStep (r i:ℂ) (by rw [Complex.norm_real,Real.norm_of_nonneg (hr i).le])
    have hMinus := hStep (-(r i:ℂ)) (by rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (hr i).le])
    rw [hab] at hPlus hMinus
    rw [hEval,Finset.prod_insert hi]
    exact (norm_affine_at_one_le (hr i) hPlus hMinus).trans_eq (by ring)

set_option maxHeartbeats 1700000 in
theorem crossoverBorderedSourcePolynomial_coeff_affine_row
    {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (D E T : Matrix I I ℂ) (V : Matrix I K ℂ) (U : Matrix K I ℂ) (p : ℕ)
    (i : I) (v : I→ℂ) :
    ∃ a b : ℂ, ∀ z,
      (crossoverBorderedSourcePolynomial (D+Matrix.diagonal (Function.update v i z)*E) T V U).coeff p
        =a+z*b := by
  let A (w : I→ℂ) : Matrix (I⊕K) (I⊕K) ℂ[X] :=
    Matrix.fromBlocks ((D+Matrix.diagonal w*E).map Polynomial.C+(X:ℂ[X]) • T.map Polynomial.C)
      (V.map Polynomial.C) (U.map Polynomial.C) 0
  let A₀ := A (Function.update v i 0)
  let j : I⊕K := Sum.inl i
  let row : I⊕K → ℂ[X] := Sum.elim (fun k ↦ Polynomial.C (E i k)) (fun _ ↦ 0)
  refine ⟨A₀.det.coeff p,(A₀.updateRow j row).det.coeff p,?_⟩
  intro z
  have hMat : A (Function.update v i z)=A₀.updateRow j (A₀ j+Polynomial.C z • row) := by
    ext (s|s) (t|t)
    all_goals simp only [A,A₀,j,row,Matrix.updateRow_apply,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply,Matrix.map_apply,Matrix.smul_apply,Matrix.diagonal_mul,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Sum.elim_inl,Sum.elim_inr]
    · by_cases hs : s=i <;> simp [hs,Function.update_of_ne,add_assoc,add_left_comm,add_comm]
    · by_cases hs : s=i <;> simp [hs]
    · simp
    · simp
  change (A (Function.update v i z)).det.coeff p=_
  rw [hMat,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,Matrix.det_updateRow_smul,
    Polynomial.coeff_add,Polynomial.coeff_C_mul]

end NHBandPoisson
