module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Solving the positive definite Gram system gives a monic
polynomial orthogonal to every lower-degree polynomial. -/

public noncomputable section

open Function Polynomial

namespace NHBandPoisson

private theorem ofFn_eq_sum_C_mul_X_pow (d : ℕ) (c : Fin d → ℝ) :
    Polynomial.ofFn d c = ∑ i : Fin d, C (c i)*X^(i:ℕ) := by
  rw [ofFn_eq_sum_monomial]
  simp only [C_mul_X_pow_eq_monomial]

@[expose] def polynomialGramMomentMap (L : ℝ[X] →ₗ[ℝ] ℝ) (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun c i := L (Polynomial.ofFn d c*X^(i:ℕ))
  map_add' c e := by
    ext i
    simp only [map_add,add_mul,Pi.add_apply]
  map_smul' a c := by
    ext i
    simp only [RingHom.id_apply,map_smul,smul_mul_assoc,Pi.smul_apply]

theorem polynomialGramMomentMap_apply (L : ℝ[X] →ₗ[ℝ] ℝ) (d : ℕ) (c : Fin d → ℝ) (i : Fin d) :
    polynomialGramMomentMap L d c i = L (Polynomial.ofFn d c*X^(i:ℕ)) :=
  rfl

private theorem moment_mul_polynomialTruncationMap (L : ℝ[X] →ₗ[ℝ] ℝ) (d : ℕ) (c : Fin d → ℝ) (p : ℝ[X]) :
    L (p*Polynomial.ofFn d c) = ∑ i : Fin d, c i*L (p*X^(i:ℕ)) := by
  rw [ofFn_eq_sum_C_mul_X_pow,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_C_mul,mul_smul_comm,map_smul,smul_eq_mul]

theorem polynomialGramMomentMap_injective (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p*p)) (d : ℕ) : Injective (polynomialGramMomentMap L d) := by
  have hKer (c : Fin d → ℝ) (hc : polynomialGramMomentMap L d c = 0) : c = 0 := by
    let p := Polynomial.ofFn d c
    have hz (i : Fin d) : L (p*X^(i:ℕ)) = 0 :=
      congrArg (fun f : Fin d → ℝ ↦ f i) hc
    have hSq : L (p*p) = 0 := by
      change L (p*Polynomial.ofFn d c) = 0
      rw [moment_mul_polynomialTruncationMap]
      simp only [hz,mul_zero,Finset.sum_const_zero]
    have hp : p = 0 := by
      by_contra hp
      exact (hL p hp).ne' hSq
    exact Polynomial.injective_ofFn d (hp.trans (map_zero _).symm)

  intro c e h
  apply sub_eq_zero.mp
  apply hKer
  rw [map_sub,h,sub_self]

private theorem polynomialTruncationMap_coeff_eq {p : ℝ[X]} {d : ℕ} (hp : p.degree < d) :
    Polynomial.ofFn d (fun i ↦ p.coeff i) = p := by
  change Polynomial.ofFn d (Polynomial.toFn d p) = p
  by_cases h0 : p = 0
  · rw [h0,map_zero,map_zero]
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt h0).mpr hp)

theorem exists_monic_polynomial_orthogonal_to_lower_degrees (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p*p)) (d : ℕ) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = d ∧
      ∀ q : ℝ[X], q.degree < d → L (p*q) = 0 := by
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective (polynomialGramMomentMap_injective L hL d)
    (fun i ↦ -L (X^d*X^(i:ℕ)))
  let q := Polynomial.ofFn d c
  let p : ℝ[X] := X^d+q
  have hq : q.degree < d := ofFn_degree_lt c
  have hm : p.Monic := monic_X_pow_add hq
  have hd' : (X^d : ℝ[X]).degree = d := by rw [degree_X_pow]
  have hd : p.natDegree = d := by
    have he : p.degree = d := by
      unfold p
      rw [degree_add_eq_left_of_degree_lt (hd' ▸ hq),hd']
    rw [degree_eq_natDegree hm.ne_zero] at he
    exact WithBot.coe_inj.mp he
  have hW (i : Fin d) : L (p*X^(i:ℕ)) = 0 := by
    have h := congrArg (fun f : Fin d → ℝ ↦ f i) hc
    change L (q*X^(i:ℕ)) = -L (X^d*X^(i:ℕ)) at h
    rw [show p*X^(i:ℕ) = X^d*X^(i:ℕ)+q*X^(i:ℕ) by unfold p; ring,map_add,h,add_neg_cancel]
  refine ⟨p,hm,hd,fun r hr ↦ ?_⟩
  rw [← polynomialTruncationMap_coeff_eq hr,moment_mul_polynomialTruncationMap]
  simp only [hW,mul_zero,Finset.sum_const_zero]

end NHBandPoisson
