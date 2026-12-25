module

public import NHBandPoisson.RevisedOpenCondition
public import Mathlib.Data.Nat.Choose.Bounds

/-! Conditional counting in Appendix B.3. Record the rounded table
together with the old rows on the modified set. This is an injection,
so a comparison with any one feasible rounding suffices. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {I Ω : Type*} [Fintype I] [DecidableEq I] {W : ℕ}
    {P : I → I → Prop} [DecidableRel P] {S D : Finset I} {U V : Finset Ω}
    {C ε : ℝ} {p : Ω → ℝ} {e : Ω → I → ℝ} {code : Ω → I → RowCode W}
    {allowed : Ω → Prop}

omit [Fintype I] in
theorem rounded_sum {r : ℝ} (hr : 0≤r) (hU : V⊆U) (hp : ∀ x∈U,0≤p x)
    (hi : Set.InjOn code ↑U)
    (h : ∀ x∈V,∃ y∈U,(∀ i∉S,code x i=code y i) ∧ p x≤r*p y) :
    (∑ x∈V,p x) ≤ (((W:ℝ)+1)^4)^S.card*r*∑ y∈U,p y := by
  classical
  choose y hy using fun x : V ↦ h x.val x.property
  let A := ↥S → RowCode W
  let f (x : V) : Ω × A := (y x,fun i ↦ code x.val i.val)
  have hf : Function.Injective f := by
    intro x z hz
    have ha : y x=y z := congrArg Prod.fst hz
    refine Subtype.ext (hi (hU x.property) (hU z.property) (funext fun i ↦ ?_))
    by_cases hS : i∈S
    · exact congrFun (congrArg Prod.snd hz) ⟨i,hS⟩
    · rw [(hy x).2.1 i hS,(hy z).2.1 i hS,ha]
  rw [← sum_attach V]
  refine le_trans (b:=∑ t∈U ×ˢ (univ : Finset A),r*p t.1)
    (sum_le_sum_of_injOn f hf.injOn (image_subset_iff.mpr fun x _ ↦ mem_product.mpr
      ⟨(hy x).1,mem_univ _⟩) (fun x _ ↦ (hy x).2.2) fun t ht _ ↦
        mul_nonneg hr (hp _ (mem_product.mp ht).1)) ?_
  rw [sum_product,mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  simp [A,RowCode,nsmul_eq_mul,mul_assoc]

def Violates (P : I → I → Prop) [DecidableRel P] (W : ℕ) (D : Finset I) (C ε : ℝ)
    (e : I → ℝ) (S : Finset I) :=
  Admissible P W ε S e ∧
    costFactor C*((S.card:ℝ)*Real.log (2*(W:ℝ))+boundaryCost P W D S e)<∑ i∈S,e i

theorem boundaryCost_nonneg {e : I → ℝ} (he : ∀ i,0≤e i) :
    0≤boundaryCost P W D S e :=
  add_nonneg (sum_nonneg fun t _ ↦ he t.2) (by positivity)

theorem violating_exp {e : I → ℝ} (hw : 0<W) (he : ∀ i,0≤e i)
    (h : Violates P W D C ε e S) :
    Real.exp (C*((S.card:ℝ)*Real.log (2*(W:ℝ))+boundaryCost P W D S e)-
        (∑ i∈S,e i)/32) ≤ (((2*(W:ℝ))^20)^S.card)⁻¹ := by
  have hh := h.2
  unfold costFactor at hh
  rw [← Real.exp_log (by positivity : 0<(((2*(W:ℝ))^20)^S.card)⁻¹),
    Real.exp_le_exp, Real.log_inv,Real.log_pow, Real.log_pow]
  push_cast
  linarith only [hh,boundaryCost_nonneg (P:=P) (W:=W) (D:=D) (S:=S) he]

theorem local_bad_sum (hw : 0<W) (hU : V⊆U) (hp : ∀ x∈U,0≤p x) (he : ∀ x∈U,∀ i,0≤e x i)
    (hi : Set.InjOn code ↑U) (h : LocalComparison P W D C ε U p e code allowed S)
    (hv : ∀ x∈V,allowed x ∧ Violates P W D C ε (e x) S) :
    (∑ x∈V,p x) ≤ (((W:ℝ)^16)^S.card)⁻¹*∑ y∈U,p y := by
  have hs : ∀ x∈V,∃ y∈U,(∀ i∉S,code x i=code y i) ∧
      p x≤(((2*(W:ℝ))^20)^S.card)⁻¹*p y := by
    intro x hx
    by_cases h₀ : 0<p x
    · obtain ⟨ha,hv⟩ := hv x hx
      obtain ⟨y,hy,hy',hyx⟩ := h x (hU hx) h₀ ha hv.1
      exact ⟨y,hy,hy',hyx.trans
        (mul_le_mul_of_nonneg_right (violating_exp hw (he _ (hU hx)) hv) (hp _ hy))⟩
    · exact ⟨x,hU hx,fun _ _ ↦ rfl,(not_lt.mp h₀).trans (mul_nonneg (by positivity) (hp _ (hU hx)))⟩
  refine (rounded_sum (by positivity) hU hp hi hs).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg hp))
  rw [← div_eq_mul_inv,← div_pow,← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hw' : 1≤(W:ℝ) := by exact_mod_cast hw
  rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  have h₁ := pow_le_pow_left₀ (by positivity : 0≤(W:ℝ)+1) (by linarith : (W:ℝ)+1≤2*W) 4
  have h₂ := pow_le_pow_left₀ (by positivity : 0≤(W:ℝ)) (by linarith : (W:ℝ)≤2*W) 16
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

end NHBandPoisson.RevisedOpen
