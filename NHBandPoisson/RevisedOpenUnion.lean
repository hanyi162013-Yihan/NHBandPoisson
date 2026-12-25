module

public import NHBandPoisson.RevisedOpenCounting
public import Mathlib.Data.Nat.Choose.Sum

/-! Take the union bound over all vertex subsets before inspecting
admissibility. Its entropy cost is absorbed by the local log term. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {I Ω : Type*} [Fintype I] [DecidableEq I] {W : ℕ}
    {P : I → I → Prop} [DecidableRel P] {D : Finset I} {U V : Finset Ω}
    {C ε : ℝ} {p : Ω → ℝ} {e : Ω → I → ℝ} {code : Ω → I → RowCode W}
    {allowed : Ω → Prop}

def subsetCost (W m : ℕ) := if m=0 then 0 else (((W:ℝ)^16)^m)⁻¹

omit [DecidableEq I] in
theorem subsetCost_sum (hw : 2≤W) (hn : Fintype.card I≤W^2) :
    (∑ S∈(univ : Finset I).powerset, subsetCost W S.card) ≤ (W:ℝ)⁻¹^11 := by
  let n := Fintype.card I
  have hw' : 2≤(W:ℝ) := by exact_mod_cast hw
  have hw₀ : 0<(W:ℝ) := by linarith
  have hn' : (n:ℝ)≤(W:ℝ)^2 := by exact_mod_cast hn
  have hm (m : ℕ) : n.choose m • subsetCost W m ≤ (W:ℝ)⁻¹^14 := by
    rw [nsmul_eq_mul,subsetCost]
    split
    · simp
    next hm =>
    have h₁ : (n.choose m:ℝ)≤((W:ℝ)^2)^m := by
      have h₂ : (1:ℝ)≤m.factorial := by exact_mod_cast Nat.factorial_pos _
      exact (Nat.choose_le_pow_div m n).trans ((div_le_self (by positivity) h₂).trans
        (pow_le_pow_left₀ (by positivity) hn' _))
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    rw [← div_eq_mul_inv,← div_pow,show (W:ℝ)^2/(W:ℝ)^16=(W:ℝ)⁻¹^14 by field_simp]
    exact pow_le_of_le_one (by positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))) hm
  rw [sum_powerset_apply_card,card_univ]
  refine (sum_le_sum (fun m _ ↦ hm m)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have h₃ : ((n+1:ℕ):ℝ)≤(W:ℝ)^3 := by
    push_cast
    nlinarith [show 1≤(W:ℝ)^2 by nlinarith]
  exact (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_eq (by field_simp)

def Controlled (P : I → I → Prop) [DecidableRel P] (W : ℕ) (D : Finset I) (C ε : ℝ)
    (e : I → ℝ) := ∀ S : Finset I,S.Nonempty → ¬Violates P W D C ε e S

theorem union_bad_sum (hw : 2≤W) (hn : Fintype.card I≤W^2) (hU : V⊆U)
    (hp : ∀ x∈U,0≤p x) (he : ∀ x∈U,∀ i,0≤e x i)
    (hi : Set.InjOn code ↑U)
    (h : ∀ S : Finset I,S.Nonempty → LocalComparison P W D C ε U p e code allowed S)
    (hv : ∀ x∈V,allowed x ∧ ¬Controlled P W D C ε (e x)) :
    (∑ x∈V,p x) ≤ (W:ℝ)⁻¹^11*∑ y∈U,p y := by
  classical
  let Q (S : Finset I) (x : Ω) := S.Nonempty ∧ Violates P W D C ε (e x) S
  let F (S : Finset I) := V.filter (Q S)
  have hF (S : Finset I) : (∑ x∈F S,p x) ≤ subsetCost W S.card*(∑ y∈U,p y) := by
    by_cases hs : S.Nonempty
    · rw [subsetCost,ite_eq_right (card_ne_zero.mpr hs)]
      refine local_bad_sum (by omega) ((filter_subset _ _).trans hU) hp he hi (h S hs) ?_
      intro x hx
      obtain ⟨hx,_,hbad⟩ := mem_filter.mp hx
      exact ⟨(hv _ hx).1,hbad⟩
    · simp [F,Q,not_nonempty_iff_eq_empty.mp hs,subsetCost]
  have hs (x : Ω) (hx : x∈V) :
      p x ≤ ∑ S∈(univ : Finset I).powerset,if Q S x then p x else 0 := by
    have hb := (hv x hx).2
    unfold Controlled at hb
    push Not at hb
    obtain ⟨S,hS,hbad⟩ := hb
    have hx' : 0≤p x := hp _ (hU hx)
    have hq : Q S x := ⟨hS,hbad⟩
    refine le_trans (b:=if Q S x then p x else 0) (by simp [hq]) ?_
    exact single_le_sum (f:=fun T ↦ if Q T x then p x else 0)
      (fun _ _ ↦ by split <;> simp [hx']) (mem_powerset.mpr (subset_univ S))
  refine (sum_le_sum hs).trans ?_
  rw [sum_comm]
  have ht (S : Finset I) : (∑ x∈V,if Q S x then p x else 0) ≤ subsetCost W S.card * ∑ y∈U,p y := by
    simpa only [F,sum_filter] using hF S
  refine (sum_le_sum fun S _ ↦ ht S).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (subsetCost_sum hw hn) (sum_nonneg hp)

end NHBandPoisson.RevisedOpen
