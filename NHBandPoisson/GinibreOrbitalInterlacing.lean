module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-! The secular polynomial of a positive corner weight has a root in each interlacing interval. -/

@[expose] public noncomputable section

open Polynomial Set

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin (n+1)

def ginibreCornerRealPolynomial (a p : I → ℝ) : ℝ[X] :=
  ∑ i : I, Polynomial.C (p i)*∏ j ∈ Finset.univ.erase i, ((Polynomial.X:ℝ[X])-Polynomial.C (a j))

theorem ginibreCornerRealPolynomial_eval (a p : I → ℝ) (t : ℝ) :
    (ginibreCornerRealPolynomial a p).eval t =
      ∑ i : I, p i*∏ j ∈ Finset.univ.erase i, (t-a j) := by
  simp only [ginibreCornerRealPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X]

theorem ginibreCornerRealPolynomial_eval_node (a p : I → ℝ) (i : I) :
    (ginibreCornerRealPolynomial a p).eval (a i) =
      p i*∏ j ∈ Finset.univ.erase i, (a i-a j) := by
  rw [ginibreCornerRealPolynomial_eval,Finset.sum_eq_single i]
  · intro j _ hj
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ i⟩) (sub_self _),mul_zero]
  · simp

theorem ginibreCornerRealPolynomial_sign_adjacent (a p : I → ℝ)
    (ha : StrictMono a) (hp : ∀ i, 0<p i) (s : Fin n) :
    (ginibreCornerRealPolynomial a p).eval (a s.castSucc)*
        (ginibreCornerRealPolynomial a p).eval (a s.succ)<0 := by
  let i := s.castSucc
  let j := s.succ
  let S := (Finset.univ.erase i).erase j
  have hij : i<j := by
    change s.val<s.val+1
    omega
  have hji : j≠i := ne_of_gt hij
  have hi : i∈Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ _⟩
  have hj : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩
  have hpos : 0<∏ t ∈ S, (a i-a t)*(a j-a t) := by
    apply Finset.prod_pos
    intro t ht
    have hti : t≠i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have htj : t≠j := (Finset.mem_erase.mp ht).1
    by_cases h : t < i
    · exact mul_pos (sub_pos.mpr (ha h)) (sub_pos.mpr (ha (h.trans hij)))
    · have ht : j < t := by
        have hi' : t.val≠i.val := fun h' ↦ hti (Fin.ext h')
        have hj' : t.val≠j.val := fun h' ↦ htj (Fin.ext h')
        change ¬t.val<s.val at h
        change s.val+1<t.val
        change t.val≠s.val at hi'
        change t.val≠s.val+1 at hj'
        omega
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (ha (hij.trans ht))) (sub_neg.mpr (ha ht))
  change (ginibreCornerRealPolynomial a p).eval (a i)*
    (ginibreCornerRealPolynomial a p).eval (a j)<0
  rw [ginibreCornerRealPolynomial_eval_node,ginibreCornerRealPolynomial_eval_node]
  have hA : (∏ t ∈ Finset.univ.erase i, (a i-a t)) =
      (∏ t ∈ S, (a i-a t))*(a i-a j) :=
    (Finset.prod_erase_mul _ _ hj).symm
  have hB : (∏ t ∈ Finset.univ.erase j, (a j-a t)) =
      (∏ t ∈ S, (a j-a t))*(a j-a i) := by
    have hS : (Finset.univ.erase j).erase i=S := by
      ext t
      simp only [S,Finset.mem_erase,Finset.mem_univ,and_true]
      exact and_comm
    rw [← hS]
    exact (Finset.prod_erase_mul _ _ hi).symm
  rw [hA,hB]
  calc
    _ = (p i*p j*(∏ t ∈ S, (a i-a t)*(a j-a t)))*((a i-a j)*(a j-a i)) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos (mul_pos (hp i) (hp j)) hpos)
      (mul_neg_of_neg_of_pos (sub_neg.mpr (ha hij)) (sub_pos.mpr (ha hij)))

theorem exists_ginibreCornerRealPolynomial_interlacing_root (a p : I → ℝ)
    (ha : StrictMono a) (hp : ∀ i, 0<p i) (s : Fin n) :
    ∃ t ∈ Ioo (a s.castSucc) (a s.succ), (ginibreCornerRealPolynomial a p).eval t=0 := by
  let f := (ginibreCornerRealPolynomial a p).eval
  let x := a s.castSucc
  let y := a s.succ
  have hxy : x<y := ha (show s.castSucc<s.succ from s.val.lt_succ_self)
  have hC : Continuous f := Polynomial.continuous _
  have hP : f x*f y<0 := ginibreCornerRealPolynomial_sign_adjacent a p ha hp s
  have hx : f x≠0 := by intro h; rw [h,zero_mul] at hP; exact (lt_irrefl _ hP)
  have hy : f y≠0 := by intro h; rw [h,mul_zero] at hP; exact (lt_irrefl _ hP)
  have hi : (0:ℝ)∈f '' Icc x y := by
    rcases lt_or_gt_of_ne hx with h₁|h₁
    · have h₂ : 0<f y := by
        by_contra! h
        exact not_le_of_gt hP (mul_nonneg_of_nonpos_of_nonpos h₁.le h)
      exact intermediate_value_Icc hxy.le hC.continuousOn ⟨h₁.le,h₂.le⟩
    · have h₂ : f y<0 := by
        by_contra! h
        exact not_le_of_gt hP (mul_nonneg h₁.le h)
      exact intermediate_value_Icc' hxy.le hC.continuousOn ⟨h₂.le,h₁.le⟩
  obtain ⟨t,ht,hT⟩ := hi
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,hT⟩
  · intro he
    subst t
    exact hx hT
  · intro he
    subst t
    exact hy hT

end NHBandPoisson
