module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Preorder.Finite

/-! The scalar causal staircase minors in the mixed-source
determinant expansion. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ} {ι : Type*} [LinearOrder ι]

def crossoverStaircaseMinor (r c : Fin n → ι) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ if c j<r i then 1 else 0

private theorem crossoverStaircaseMinor_mem_filter_iff
    (c : Fin n → ι) (hc : Monotone c) (x : ι) (j : Fin n) :
    c j<x ↔ j.val<((Finset.univ : Finset (Fin n)).filter (fun i ↦ c i<x)).card := by
  let s := (Finset.univ : Finset (Fin n)).filter (fun i ↦ c i<x)
  constructor
  · intro h
    have hs : Finset.Iic j⊆s := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc (Finset.mem_Iic.mp hi)).trans_lt h⟩
    have hC := Finset.card_le_card hs
    rw [Fin.card_Iic] at hC
    change j.val<s.card
    omega
  · intro h
    change j.val<s.card at h
    by_contra h'
    have hs : s⊆Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      by_contra hi'
      exact h' ((hc (le_of_not_gt hi')).trans_lt ((Finset.mem_filter.mp hi).2))
    have hC := Finset.card_le_card hs
    rw [Fin.card_Iio] at hC
    omega

/-- In a nonzero staircase minor each selected row contributes
one new selected column. -/
theorem crossoverStaircaseMinor_det_and_order_of_ne_zero
    (r c : Fin n → ι) (hr : Monotone r) (hc : Monotone c)
    (hDet : (crossoverStaircaseMinor r c).det≠0) :
    (crossoverStaircaseMinor r c).det=1 ∧ (∀ i j, c j < r i ↔ j ≤ i) := by
  let s (i : Fin n) := (Finset.univ : Finset (Fin n)).filter (fun j ↦ c j<r i)
  let p (i : Fin n) := (s i).card
  have hEntry (i j : Fin n) : c j<r i ↔ j.val<p i :=
    crossoverStaircaseMinor_mem_filter_iff c hc (r i) j
  have hPos (i : Fin n) : 0<p i := by
    by_contra h
    apply hDet
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have hj : ¬c j<r i := by rw [hEntry]; omega
    simp [crossoverStaircaseMinor,hj]
  have hLe (i : Fin n) : p i≤n := by
    simpa only [p,s,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_le (s:=(Finset.univ : Finset (Fin n))) (p:=fun j ↦ c j<r i))
  have hInj : Function.Injective p := by
    intro i j hij
    by_contra hn
    apply hDet
    apply Matrix.det_zero_of_row_eq hn
    funext e
    change (if c e<r i then (1:ℂ) else 0)=(if c e<r j then 1 else 0)
    simp only [hEntry,hij]
  have hMono : Monotone p := by
    intro i j hij
    apply Finset.card_le_card
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.trans_le (hr hij)⟩
  let f (i : Fin n) : Fin n := ⟨p i-1,by have := hPos i; have := hLe i; omega⟩
  have hf : StrictMono f := by
    intro i j hij
    have hp := lt_of_le_of_ne (hMono hij.le) (hInj.ne hij.ne)
    change p i-1<p j-1
    have := hPos i
    omega
  have hp (i : Fin n) : p i=i.val+1 := by
    have he := congrArg Fin.val (hf.apply_eq (x:=i))
    change p i-1=i.val at he
    have := hPos i
    omega
  have hOrder (i j : Fin n) : c j < r i ↔ j ≤ i := by
    rw [hEntry,hp]
    change j.val < i.val+1 ↔ j.val ≤ i.val
    omega
  refine ⟨?_,hOrder⟩
  have hT : (crossoverStaircaseMinor r c).IsLowerTriangular := by
    intro i j hij
    change i<j at hij
    change (if c j<r i then (1:ℂ) else 0)=0
    rw [ite_eq_right (by rw [hEntry,hp]; omega)]
  rw [Matrix.det_of_isLowerTriangular _ hT]
  apply Finset.prod_eq_one
  intro i _
  change (if c i<r i then (1:ℂ) else 0)=1
  rw [ite_eq_left (by rw [hEntry,hp]; omega)]

theorem crossoverStaircaseMinor_det_eq_zero_or_one
    (r c : Fin n → ι) (hr : Monotone r) (hc : Monotone c) :
    (crossoverStaircaseMinor r c).det=0 ∨ (crossoverStaircaseMinor r c).det=1 := by
  by_cases h : (crossoverStaircaseMinor r c).det=0
  · exact Or.inl h
  · exact Or.inr (crossoverStaircaseMinor_det_and_order_of_ne_zero r c hr hc h).1

/-- Diagonal weights and the source scalar contribute their ordinary
products to a causal minor. -/
theorem det_weighted_crossoverStaircaseMinor (r c : Fin n → ι)
    (a b : Fin n → ℂ) (t : ℂ) :
    Matrix.det (fun i j ↦ t*a i*(crossoverStaircaseMinor r c i j)*(b j)⁻¹ :
      Matrix (Fin n) (Fin n) ℂ) =
      t^n * (∏ i, a i) * (∏ i, (b i)⁻¹) * (crossoverStaircaseMinor r c).det := by
  have hEq : (fun i j ↦ t*a i*(crossoverStaircaseMinor r c i j)*(b j)⁻¹ :
      Matrix (Fin n) (Fin n) ℂ) =
      t • (Matrix.diagonal a * crossoverStaircaseMinor r c * Matrix.diagonal (fun i ↦ (b i)⁻¹)) := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,smul_eq_mul]
    ring
  rw [hEq,Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  ring

/-- The exponential weighting of a nonzero scalar causal minor is
the product of the height increments across ordered disjoint intervals. -/
theorem norm_det_exp_weighted_crossoverStaircaseMinor
    (r c : Fin n → ι) (hr : Monotone r) (hc : Monotone c) (h : ι→ℝ) (t : ℂ)
    (hDet : (crossoverStaircaseMinor r c).det≠0) :
    let A : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ t*(Real.exp (h (r i)):ℂ)*
      crossoverStaircaseMinor r c i j*(Real.exp (h (c j)):ℂ)⁻¹
    ‖A.det‖=‖t‖^n*Real.exp (∑ i,(h (r i)-h (c i))) ∧
      (∀ i,c i<r i) ∧ (∀ i j,i<j → r i≤c j) := by
  intro A
  obtain ⟨hOne,hOrder⟩ := crossoverStaircaseMinor_det_and_order_of_ne_zero r c hr hc hDet
  refine ⟨?_,fun i ↦ (hOrder i i).mpr le_rfl,fun i j hij ↦ le_of_not_gt (fun hh ↦ ?_)⟩
  · unfold A
    rw [det_weighted_crossoverStaircaseMinor,hOne,mul_one]
    simp only [norm_mul,norm_pow,norm_prod,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    simp only [← Real.exp_neg,← Real.exp_sum,← Real.exp_add,Finset.sum_add_distrib,
      Finset.sum_neg_distrib,sub_eq_add_neg,mul_assoc]
  · exact (not_le_of_gt hij) ((hOrder i j).mp hh)

end NHBandPoisson
