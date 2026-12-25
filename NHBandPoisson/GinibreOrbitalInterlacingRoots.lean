module

public import NHBandPoisson.GinibreOrbitalInterlacing
public import Mathlib.Algebra.Polynomial.Roots

/-! The positive secular weights and the ordered interlacing roots determine one another. -/

@[expose] public noncomputable section

open Polynomial Set

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin (n+1)

theorem natDegree_ginibreProd_X_sub_C {J : Type*} (a : J → ℝ) (S : Finset J) :
    (∏ j ∈ S, ((Polynomial.X:ℝ[X])-Polynomial.C (a j))).natDegree = S.card := by
  rw [Polynomial.natDegree_prod_of_monic S _ (fun j _ ↦ Polynomial.monic_X_sub_C (a j))]
  simp

theorem natDegree_ginibreCornerRealPolynomial_le (a p : I → ℝ) :
    (ginibreCornerRealPolynomial a p).natDegree ≤ n := by
  classical
  unfold ginibreCornerRealPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_ginibreProd_X_sub_C,Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

theorem coeff_ginibreCornerRealPolynomial_top (a p : I → ℝ) :
    (ginibreCornerRealPolynomial a p).coeff n = ∑ i : I, p i := by
  classical
  unfold ginibreCornerRealPolynomial
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul]
  have h : (∏ j ∈ Finset.univ.erase i, ((Polynomial.X:ℝ[X])-Polynomial.C (a j))).natDegree = n := by
    rw [natDegree_ginibreProd_X_sub_C,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hCoeff : (∏ j ∈ Finset.univ.erase i, ((Polynomial.X:ℝ[X])-Polynomial.C (a j))).coeff n = 1 :=
    (congrArg _ h.symm).trans (Polynomial.monic_prod_X_sub_C a (Finset.univ.erase i)).leadingCoeff
  rw [hCoeff,mul_one]

def GinibreStrictInterlace (a : I → ℝ) (b : Fin n → ℝ) : Prop :=
  ∀ i, a i.castSucc < b i ∧ b i < a i.succ

theorem GinibreStrictInterlace.strictMono {a : I → ℝ} {b : Fin n → ℝ}
    (h : GinibreStrictInterlace a b) (ha : Monotone a) : StrictMono b := by
  intro i j hij
  have hh : i.succ ≤ j.castSucc := by
    change i.val+1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  exact ((h i).2.trans_le (ha hh)).trans (h j).1

theorem exists_ginibreCornerRealPolynomial_roots (a p : I → ℝ)
    (ha : StrictMono a) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    ∃ b : Fin n → ℝ, GinibreStrictInterlace a b ∧
      ginibreCornerRealPolynomial a p = ∏ i : Fin n, (Polynomial.X-Polynomial.C (b i)) := by
  classical
  choose b hb hz using exists_ginibreCornerRealPolynomial_interlacing_root a p ha hp
  have hb' : GinibreStrictInterlace a b := hb
  refine ⟨b,hb',?_⟩
  have hm := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
    (natDegree_ginibreCornerRealPolynomial_le a p) (by rwa [coeff_ginibreCornerRealPolynomial_top])
  symm
  apply Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff
  · apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact Polynomial.pairwise_coprime_X_sub_C (hb'.strictMono ha.monotone).injective hij
    · intro i
      exact Polynomial.dvd_iff_isRoot.mpr (hz i)
  · rw [natDegree_ginibreProd_X_sub_C]
    simpa using natDegree_ginibreCornerRealPolynomial_le a p
  · rw [(Polynomial.monic_prod_X_sub_C b Finset.univ).leadingCoeff,hm.leadingCoeff]

def ginibreInterlaceWeight (a : I → ℝ) (b : Fin n → ℝ) (i : I) : ℝ :=
  (∏ j : Fin n, (a i-b j))/(∏ j ∈ Finset.univ.erase i, (a i-a j))

theorem ginibreCornerRealPolynomial_interlaceWeight (a : I → ℝ) (b : Fin n → ℝ)
    (ha : Function.Injective a) :
    ginibreCornerRealPolynomial a (ginibreInterlaceWeight a b) =
      ∏ j : Fin n, (Polynomial.X-Polynomial.C (b j)) := by
  classical
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ ha
  · intro i
    rw [ginibreCornerRealPolynomial_eval_node,ginibreInterlaceWeight]
    have h : (∏ j ∈ Finset.univ.erase i, (a i-a j)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hj).1 (ha h.symm))
    rw [div_mul_cancel₀ _ h,Polynomial.eval_prod]
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  · rw [natDegree_ginibreProd_X_sub_C]
    simp only [Finset.card_univ,Fintype.card_fin]
    exact max_lt (Nat.lt_succ_of_le (natDegree_ginibreCornerRealPolynomial_le _ _)) (Nat.lt_succ_self _)

theorem sum_ginibreInterlaceWeight (a : I → ℝ) (b : Fin n → ℝ)
    (ha : Function.Injective a) : ∑ i, ginibreInterlaceWeight a b i = 1 := by
  rw [← coeff_ginibreCornerRealPolynomial_top,ginibreCornerRealPolynomial_interlaceWeight a b ha]
  have h : (∏ j : Fin n, ((Polynomial.X:ℝ[X])-Polynomial.C (b j))).natDegree = n := by
    rw [natDegree_ginibreProd_X_sub_C]
    simp
  exact (congrArg _ h.symm).trans (Polynomial.monic_prod_X_sub_C b Finset.univ).leadingCoeff

theorem ginibreInterlaceWeight_pos (a : I → ℝ) (b : Fin n → ℝ)
    (ha : StrictMono a) (hb : GinibreStrictInterlace a b) (i : I) :
    0 < ginibreInterlaceWeight a b i := by
  classical
  have hProd (f : I → ℝ) : (∏ j ∈ Finset.univ.erase i, f j) = ∏ j : Fin n, f (i.succAbove j) := by
    symm
    apply Finset.prod_bij (fun j _ ↦ i.succAbove j)
    · intro j _
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _,Finset.mem_univ _⟩
    · intro j _ k _ hjk
      exact Fin.succAbove_right_injective hjk
    · intro j hj
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
      exact ⟨k,Finset.mem_univ k,hk⟩
    · intros
      rfl
  unfold ginibreInterlaceWeight
  rw [hProd,← Finset.prod_div_distrib]
  apply Finset.prod_pos
  intro j _
  rcases lt_or_ge j.castSucc i with hj|hj
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    have hji : j.succ ≤ i := Fin.castSucc_lt_iff_succ_le.mp hj
    exact div_pos (sub_pos.mpr ((hb j).2.trans_le (ha.monotone hji))) (sub_pos.mpr (ha hj))
  · rw [Fin.succAbove_of_le_castSucc _ _ hj]
    have hji : i < j.succ := Fin.le_castSucc_iff.mp hj
    exact div_pos_of_neg_of_neg (sub_neg.mpr ((ha.monotone hj).trans_lt (hb j).1))
      (sub_neg.mpr (ha hji))

theorem ginibreInterlaceWeight_eq_of_factorization (a p : I → ℝ) (b : Fin n → ℝ)
    (ha : Function.Injective a)
    (h : ginibreCornerRealPolynomial a p = ∏ j : Fin n, (Polynomial.X-Polynomial.C (b j))) :
    ginibreInterlaceWeight a b = p := by
  funext i
  have hi := congrArg (Polynomial.eval (a i)) h
  rw [ginibreCornerRealPolynomial_eval_node,Polynomial.eval_prod] at hi
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hi
  unfold ginibreInterlaceWeight
  rw [← hi,mul_div_cancel_right₀]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hj).1 (ha h.symm))

end NHBandPoisson
