module

public import NHBandPoisson.RevisedRingLocal
public import NHBandPoisson.RevisedOpenCosts

/-! First apply the global comparison with the current set to zero.
On the remaining tables the current is small, so arbitrary subsets can
be rounded with their exterior fixed. -/

@[expose] public noncomputable section

open Finset Filter
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} [NeZero n] {δ q : ℝ} {r : Fin n → Fin n}
  {h : (Fin n → Fin W) → ℝ} {V : Finset (Config W n)}

def currentCap (δ : ℝ) := 4 * costFactor (roundCost δ 0)
def localCap (δ : ℝ) := roundCost δ (currentCap δ)
def energyCap (δ : ℝ) := energyConstant (localCap δ) (threshold δ)

theorem currentCap_nonneg (hδ : 0<δ) : 0≤currentCap δ := by
  unfold currentCap costFactor roundCost
  positivity

theorem localCap_nonneg (hδ : 0<δ) : 0≤localCap δ := by
  have := currentCap_nonneg hδ
  unfold localCap roundCost
  positivity

theorem threshold_pos (hδ : 0<δ) : 0<threshold δ := by
  unfold threshold
  positivity

theorem energyCap_one (hδ : 0<δ) : 1≤energyCap δ :=
  energyConstant_one (localCap_nonneg hδ) (threshold_pos hδ)

structure CountScales (W : ℕ) (δ q : ℝ) : Prop where
  base : RoundScales W δ 0 q
  localScale : RoundScales W δ (currentCap δ) q
  threshold_one : threshold δ ≤ 1
  width : 2≤W
  small : costFactor (localCap δ)*Real.log (2*(W:ℝ))≤threshold δ*W

theorem countScales_eventually (hδ : 0<δ) (hδ' : δ<1) :
    ∀ᶠ W : ℕ in atTop, ∀ q, 0≤q → q≤1-δ → CountScales W δ q := by
  filter_upwards [roundScales_eventually hδ (le_refl 0),
    roundScales_eventually hδ (currentCap_nonneg hδ),eventually_ge_atTop 2,
    rounding_eventually (threshold_pos hδ) (localCap δ)] with W hb hs hW hm q hq hq'
  exact ⟨hb q hq hq',hs q hq hq',by unfold threshold; nlinarith,hW,hm⟩

def globalGood (δ q : ℝ) (x : Config W n) :=
  (∑ i,energy q x i) ≤ costFactor (roundCost δ 0)*((n:ℝ)*Real.log (2*(W:ℝ)))

theorem global_tail (hn : 3≤n) (hs : CountScales W δ q) (hr : ∀ i, Adjacent (r i) i)
    (hh : ∀ l, 0≤h l)
    (hc : ∀ l l' (S : Finset (Fin n)), (∀ i∉S,l' i=l i) → h l ≤ (W:ℝ)^(3*S.card)*h l')
    (hv : V ⊆ carrier Adjacent W) (hb : ∀ x∈V, ¬globalGood δ q x) :
    (∑ x∈V,weight q r h x) ≤ (W:ℝ)⁻¹^11 * ∑ x∈carrier Adjacent W,weight q r h x := by
  have hshape := bandShape_ring hn
  have hu := local_comparison (S:=univ) (allowed:=fun _ ↦ True) hshape hs.base hr hh hc
    (fun _ _ _ ↦ Or.inl rfl)
  have hp := fun x (_ : x∈carrier Adjacent W) ↦ weight_nonneg hs.base.nonneg r hh x
  have he := fun (x : Config W n) (_ : x∈carrier Adjacent W) ↦ energy_nonneg q x
  have hbad (x) (hx : x∈V) : True ∧ Violates Adjacent W ∅ (roundCost δ 0) (threshold δ)
      (energy q x) univ := by
    refine ⟨trivial,?_,?_⟩
    · simp [Admissible,mem_edgeBoundary]
    · simpa [boundaryCost,edgeBoundary] using lt_of_not_ge (hb x hx)
  have h₀ := local_bad_sum hs.base.width hv hp he (encode_injOn hshape W) hu hbad
  refine h₀.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg hp))
  rw [card_univ,Fintype.card_fin,← pow_mul,← inv_pow]
  exact pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hs.base.width)) (by omega)

theorem local_tail (hn : 3≤n) (hn' : n≤W^2) (hs : CountScales W δ q)
    (hr : ∀ i, Adjacent (r i) i) (hh : ∀ l, 0≤h l)
    (hc : ∀ l l' (S : Finset (Fin n)), (∀ i∉S,l' i=l i) → h l ≤ (W:ℝ)^(3*S.card)*h l')
    (hv : V ⊆ carrier Adjacent W)
    (hb : ∀ x∈V, globalGood δ q x ∧ ¬∀ i, energy q x i ≤ energyCap δ * Real.log (2*(W:ℝ))) :
    (∑ x∈V,weight q r h x) ≤ (W:ℝ)⁻¹^11 * ∑ x∈carrier Adjacent W,weight q r h x := by
  have hshape := bandShape_ring hn
  have hu (S : Finset (Fin n)) (_ : S.Nonempty) :=
    local_comparison (S:=S) (allowed:=globalGood δ q) hshape hs.localScale hr hh hc
      (fun _ hx ht ↦ Or.inr (flux_of_total hshape hx hs.base.width ht))
  refine union_bad_sum hs.width (by simpa using hn') hv
    (fun x _ ↦ weight_nonneg hs.base.nonneg r hh x) (fun x _ ↦ energy_nonneg q x)
    (encode_injOn hshape W) hu ?_
  intro x hx
  refine ⟨(hb _ hx).1,fun h ↦ (hb _ hx).2 ?_⟩
  exact h.ring (energy_nonneg q x) (threshold_pos hs.base.positive) hs.threshold_one
    (localCap_nonneg hs.base.positive) hs.small (zero_le_one.trans hs.base.log)

theorem energy_tail (hn : 3≤n) (hn' : n≤W^2) (hs : CountScales W δ q)
    (hr : ∀ i, Adjacent (r i) i) (hh : ∀ l, 0≤h l)
    (hc : ∀ l l' (S : Finset (Fin n)), (∀ i∉S,l' i=l i) → h l ≤ (W:ℝ)^(3*S.card)*h l')
    (hv : V ⊆ carrier Adjacent W)
    (hb : ∀ x∈V, ¬∀ i, energy q x i ≤ energyCap δ * Real.log (2*(W:ℝ))) :
    (∑ x∈V,weight q r h x) ≤ 2*(W:ℝ)⁻¹^5 * ∑ x∈carrier Adjacent W,weight q r h x := by
  classical
  rw [← sum_filter_add_sum_filter_not V (globalGood δ q)]
  refine (add_le_add (local_tail hn hn' hs hr hh hc ((filter_subset _ _).trans hv)
    (fun x hx ↦ ⟨(mem_filter.mp hx).2,hb _ (mem_filter.mp hx).1⟩))
    (global_tail hn hs hr hh hc ((filter_subset _ _).trans hv)
      (fun _ hx ↦ (mem_filter.mp hx).2))).trans ?_
  rw [← two_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (sum_nonneg fun x _ ↦ weight_nonneg hs.base.nonneg r hh x)
  exact pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hs.base.width)) (by decide)

end NHBandPoisson.RevisedRing
