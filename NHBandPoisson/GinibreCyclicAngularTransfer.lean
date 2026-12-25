module

public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Group

/-! The ordered cyclic product is preserved up to conjugacy under the angular change of increments. -/

@[expose] public section

namespace NHBandPoisson

def ginibreOrderedProduct {G : Type*} [Monoid G] (g : ℕ → G) (n : ℕ) : G :=
  (List.ofFn fun i : Fin n ↦ g i.val).prod

theorem ginibreOrderedProduct_succ {G : Type*} [Monoid G] (g : ℕ → G) (n : ℕ) :
    ginibreOrderedProduct g (n+1) = ginibreOrderedProduct g n*g n := by
  unfold ginibreOrderedProduct
  rw [List.ofFn_succ',List.prod_concat]
  rfl

theorem ginibreOrderedProduct_conjugate_edges {G : Type*} [Group G] (g ω : ℕ → G) (n : ℕ) :
    ginibreOrderedProduct (fun i ↦ (ω i)⁻¹*g i*ω (i+1)) n =
      (ω 0)⁻¹*ginibreOrderedProduct g n*ω n := by
  induction n with
  | zero => simp [ginibreOrderedProduct]
  | succ n ih =>
    rw [ginibreOrderedProduct_succ,ginibreOrderedProduct_succ,ih]
    group

/-- Transfer a factor back by one site. The two factors at each original site commute,
and factors from different sites can be noncommuting. -/
theorem ginibreOrderedProduct_transfer {G : Type*} [Group G]
    (a b : ℕ → G) (n : ℕ) (hComm : ∀ i, Commute (a (i+1)) (b i)) :
    ginibreOrderedProduct (fun i ↦ a i*b i) n =
      a 0*ginibreOrderedProduct (fun i ↦ a (i+1)*b i) n*(a n)⁻¹ := by
  have h := ginibreOrderedProduct_conjugate_edges (fun i ↦ a (i+1)*b i) (fun i ↦ (a i)⁻¹) n
  have hEdge (i : ℕ) : a i*(a (i+1)*b i)*(a (i+1))⁻¹ = a i*b i := by
    rw [(hComm i).eq]
    group
  simp only [inv_inv] at h
  simpa only [hEdge] using h

theorem ginibreOrderedProduct_transfer_eq_one_iff {G : Type*} [Group G] (a b : ℕ → G)
    (n : ℕ) (hComm : ∀ i, Commute (a (i+1)) (b i)) (h : a n=a 0) :
    ginibreOrderedProduct (fun i ↦ a i*b i) n=1 ↔
      ginibreOrderedProduct (fun i ↦ a (i+1)*b i) n=1 := by
  rw [ginibreOrderedProduct_transfer a b n hComm,h]
  constructor
  · intro hn
    have hh := congrArg (fun x : G ↦ (a 0)⁻¹*x*a 0) hn
    simpa [mul_assoc] using hh
  · intro hn
    simp [hn]

end NHBandPoisson
