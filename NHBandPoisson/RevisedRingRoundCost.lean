module

public import NHBandPoisson.RevisedRingRoundTable

/-! The energy of a replacement on any set is controlled by the
cardinality of the set and the energies just outside its boundary. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} {δ D q : ℝ} [NeZero n] {P : Fin n → Fin n → Prop} [DecidableRel P]
  {physical S : Finset (Fin n)} {x : Config W n}

theorem energy_nonneg (q : ℝ) (x : Config W n) (i : Fin n) : 0 ≤ energy q x i := rowCost_nonneg

theorem boundary_nonneg (P : Fin n → Fin n → Prop) [DecidableRel P] (W : ℕ)
    (physical S : Finset (Fin n)) (q : ℝ) (x : Config W n) :
    0 ≤ boundaryCost P W physical S (energy q x) := by
  rw [← rowBudget_sum]
  exact sum_nonneg fun _ _ ↦ rowBudget_nonneg (energy_nonneg _ _) _

private theorem scalar_energy {a b c u K : ℝ} (he : u+a+b+c=0)
    (hu : u^2≤1) (hK : 2≤K) (ha : a^2 ≤ K) (hc : c^2 ≤ K) :
    u^2+(a^2+(b^2+(c^2+0))) ≤ 10*K := by
  have hb : b = -(u+a+c) := by linarith only [he]
  rw [hb]
  linarith only [hu,hK,ha,hc,sq_nonneg (a-c),sq_nonneg (a-u),sq_nonneg (c-u)]

namespace RoundData

variable (h : RoundData P physical S δ D q x)
include h

theorem floor_close {i : Fin n} (hi : i∈S) :
    let l := (((rounded P S q x).1 i).val:ℝ)
    l ≤ W*q ∧ W*q ≤ l+1 := by
  intro l
  unfold l
  rw [h.forced_floor hi]
  exact ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg W) h.scales.nonneg),(Nat.lt_floor_add_one _).le⟩

theorem rounded_energy {i : Fin n} (hi : i∈S) :
    energy q (rounded P S q x) i ≤
      20*((D+1)*Real.log (2*(W:ℝ)) + rowBudget P physical S W (energy q x) i) := by
  let y := rounded P S q x
  let b := row y.2 i
  let B := rowBudget P physical S W (energy q x) i
  let u := ((y.1 i).val:ℝ)-W*q
  let d (j : Fin 3) := (b j:ℝ)-W*(1-q)/3
  have hw : 0<(W:ℝ) := Nat.cast_pos.mpr h.scales.width
  have hu : u^2≤1 := by
    have h' := h.floor_close hi
    have h₁ : u≤0 := sub_nonpos.mpr h'.1
    have h₂ : -1≤u := by unfold u y; linarith only [h'.2]
    nlinarith only [h₁,h₂]
  have he : u + d 0 + d 1 + d 2 = 0 := by
    have hr : ∑ j,b j = W-(y.1 i).val := row_sum h.shape h.rounded_mem i
    have hr' := congrArg (fun a : ℕ ↦ (a:ℝ)) hr
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Finset.univ_eq_empty, sum_empty,
      Nat.cast_sub (y.1 i).isLt.le] at hr'
    push_cast at hr'
    unfold d u
    norm_num at hr'
    linarith only [hr']
  have hne : (1:Fin n)≠0 := by
    intro h'
    have hv := congrArg Fin.val h'
    rw [Fin.val_one',Nat.mod_eq_of_lt (by have := h.shape.size; omega),Fin.val_zero] at hv
    omega
  have ha : d 0 ^ 2 ≤ charge W D B := by
    have hL : i≠i-1 := fun he ↦ hne (sub_eq_self.mp he.symm)
    change (((rounded P S q x).2 i (i-1):ℝ)-margin W q)^2 ≤ _
    simp only [rounded,hL,false_and,ite_false]
    exact (h.edge_estimate (j:=i-1) hi ((adjacent_iff_add_one _ _).mpr (by simp))).2
  have hc : d 2 ^ 2 ≤ charge W D B := by
    have hR : i≠i+1 := fun he ↦ hne (add_eq_left.mp he.symm)
    change (((rounded P S q x).2 i (i+1):ℝ)-margin W q)^2 ≤ _
    simp only [rounded,hR,false_and,ite_false]
    exact (h.edge_estimate (j:=i+1) hi ((adjacent_iff_add_one _ _).mpr (by simp))).2
  change (u^2+∑ j,d j^2)/W ≤ 20*((D+1)*Real.log (2*(W:ℝ))+B)
  rw [div_le_iff₀ hw,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Finset.univ_eq_empty,sum_empty]
  refine (scalar_energy he hu (h.charge_one i) ha hc).trans_eq ?_
  unfold charge B
  ring

theorem energy_sum :
    (∑ i∈S,energy q (rounded P S q x) i) ≤
      20*(D+1)*((S.card:ℝ)*Real.log (2*(W:ℝ)) + boundaryCost P W physical S (energy q x)) := by
  refine (sum_le_sum (fun _ hi ↦ h.rounded_energy hi)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,rowBudget_sum]
  linarith only [mul_nonneg h.scales.cost (boundary_nonneg P W physical S q x)]

end RoundData
end NHBandPoisson.RevisedRing
