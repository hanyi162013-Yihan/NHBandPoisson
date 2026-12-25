module

public import NHBandPoisson.RevisedRingRoundCost

/-! Appendix B.3, steps 2 and 3. The estimate holds for any set of
vertices. The designated cells, multiplicity coefficient and independent
row factors are charged separately. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} {δ D q : ℝ} [NeZero n] {P : Fin n → Fin n → Prop} [DecidableRel P]
  {physical S : Finset (Fin n)} {x : Config W n} {r : Fin n → Fin n}
  {h : (Fin n → Fin W) → ℝ}

def roundCost (δ D : ℝ) := 16+120/δ*(D+1)

def rowProduct (q : ℝ) (x : Config W n) :=
  ∏ i, rowWeight W q (x.1 i).val (row x.2 i)

theorem rowProduct_nonneg (hq : 0≤q) (x : Config W n) : 0≤rowProduct q x :=
  prod_nonneg fun _ _ ↦ rowWeight_nonneg hq

omit [NeZero n] in
theorem designated_nonneg (r : Fin n → Fin n) (B : Table (Fin n)) : 0 ≤ designated r B :=
  prod_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem weight_pos_cells (hp : 0 < weight q r h x) (j : Fin n) : 0 < x.2 (r j) j := by
  by_contra! h'
  have hz : designated r x.2 = 0 := prod_eq_zero (mem_univ j) (by simp [Nat.eq_zero_of_le_zero h'])
  simp [weight,hz] at hp

namespace RoundData

variable (g : RoundData P physical S δ D q x)
include g

theorem designated_compare (hr : ∀ j, P (r j) j) (hp : 0 < weight q r h x) :
    designated r x.2 ≤ (W:ℝ)^S.card * designated r (rounded P S q x).2 := by
  let c (j) : ℝ := if j∈S then (W:ℝ) else 1
  have he : (∏ j, c j) = (W:ℝ)^S.card := by simp [c]
  rw [← he,designated,designated,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  by_cases hj : j∈S
  · have hy : 1 ≤ ((rounded P S q x).2 (r j) j:ℝ) := by
      exact_mod_cast g.preserve_pos (hr j) (weight_pos_cells hp j)
    unfold c
    rw [ite_eq_left hj]
    exact (show (x.2 (r j) j:ℝ) ≤ W by exact_mod_cast cell_le g.feasible _ _).trans
      (le_mul_of_one_le_right (by positivity) hy)
  · have hn : ¬(r j=j ∧ r j∈S) := by rintro ⟨he,hr⟩; exact hj (he ▸ hr)
    simp [c,rounded,roundEdge,hj,hn]

theorem products :
    let y := rounded P S q x
    let L := Real.log (2*(W:ℝ))
    rowProduct q x ≤ Real.exp (12*S.card*L + 6/δ*(∑ i∈S,energy q y i) -
      (∑ i∈S,energy q x i)/32) * rowProduct q y := by
  intro y L
  let t (i) := 12*L + 6/δ*energy q y i - energy q x i/32
  let c (i) := if i∈S then Real.exp (t i) else 1
  have he : (∏ i,c i) =
      Real.exp (12*S.card*L + 6/δ*(∑ i∈S,energy q y i) - (∑ i∈S,energy q x i)/32) := by
    have hc : (∏ i,c i) = ∏ i∈S,Real.exp (t i) := by simp [c]
    rw [hc,← Real.exp_sum]
    congr 1
    unfold t
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_div]
    ring
  rw [← he,rowProduct,rowProduct,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ rowWeight_nonneg g.scales.nonneg) fun i _ ↦ ?_
  by_cases hi : i∈S
  · have hs := g.scales
    have hu := rowWeight_upper hs.width hs.nonneg (hs.bulk.trans (by linarith [hs.positive]))
      (x.1 i).isLt.le (row_sum g.shape g.feasible i)
    have hl := rowWeight_lower hs.width hs.log hs.positive hs.bulk
      (g.floor_close hi).1 (g.floor_close hi).2 (row_sum g.shape g.rounded_mem i)
    unfold c
    rw [ite_eq_left hi]
    refine hu.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _)))
    rw [← Real.exp_add]
    change Real.exp (-energy q x i/32) = Real.exp (t i + -(12*L+6/δ*energy q y i))
    unfold t
    congr 1
    ring
  · have he := rounded_outside (q:=q) (P:=P) (x:=x) hi
    simp only [c,ite_eq_right hi,one_mul,y,he.1,row,he.2,le_refl]

theorem change_bound :
    let y := rounded P S q x
    let L := Real.log (2*(W:ℝ))
    (W:ℝ)^(3*S.card) * W^S.card *
      Real.exp (12*S.card*L + 6/δ*(∑ i∈S,energy q y i) - (∑ i∈S,energy q x i)/32) ≤
      Real.exp (roundCost δ D * (S.card*L + boundaryCost P W physical S (energy q x)) -
        (∑ i∈S,energy q x i)/32) := by
  intro y L
  have hw : 0 < (W:ℝ) := Nat.cast_pos.mpr g.scales.width
  have hδ := g.scales.positive
  have hb := boundary_nonneg P W physical S q x
  have hlog : Real.log (W:ℝ) ≤ L := Real.log_le_log hw (by linarith)
  rw [← pow_add,← Real.exp_log (by positivity : 0<(W:ℝ)),← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  unfold roundCost
  have hs : (∑ i∈S,energy q y i) ≤
      20*(D+1)*((S.card:ℝ)*L + boundaryCost P W physical S (energy q x)) := g.energy_sum
  simp only [div_eq_mul_inv] at *
  linarith only [hb,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg S.card),
    mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hδ.le)]

end RoundData

theorem local_comparison {allowed : Config W n → Prop}
    (hs : BandShape P physical) (hsc : RoundScales W δ D q) (hr : ∀ j, P (r j) j)
    (hh : ∀ l, 0≤h l)
    (hchange : ∀ l l' (S : Finset (Fin n)), (∀ i∉S,l' i=l i) → h l ≤ (W:ℝ)^(3*S.card)*h l')
    (hf : ∀ x∈carrier P W, allowed x → S=univ ∨ Flux D x) :
    LocalComparison P W physical (roundCost δ D) (threshold δ) (carrier P W)
      (weight q r h) (energy q) encode allowed S := by
  intro x hx hp ha ho
  have g : RoundData P physical S δ D q x := ⟨hs,hsc,hx,hf x hx ha,ho⟩
  let y := rounded P S q x
  refine ⟨y,g.rounded_mem,fun _ hi ↦ rounded_code hi,?_⟩
  have hh' := hchange x.1 y.1 S (fun _ hi ↦ (rounded_outside hi).1)
  have h₀ := mul_le_mul hh' (g.designated_compare hr hp) (designated_nonneg _ _)
    (mul_nonneg (by positivity) (hh _))
  have h₁ := mul_le_mul h₀ g.products (rowProduct_nonneg hsc.nonneg x)
    (mul_nonneg (mul_nonneg (by positivity) (hh _)) (mul_nonneg (by positivity) (designated_nonneg _ _)))
  refine h₁.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right g.change_bound
    (weight_nonneg hsc.nonneg r hh y)))
  unfold weight rowProduct y
  ac_rfl

end NHBandPoisson.RevisedRing
