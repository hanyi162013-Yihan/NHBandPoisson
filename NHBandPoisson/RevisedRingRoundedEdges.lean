module

public import NHBandPoisson.RevisedRingSkew

/-! Round a set of rows while preserving all exterior cells. On an
interior edge the excess in either direction is retained, so the current
is unchanged. For a global replacement the current is reset to zero. -/

@[expose] public noncomputable section

open Finset Filter
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing Topology

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} {δ D q : ℝ} [NeZero n] {P : Fin n → Fin n → Prop} [DecidableRel P]
  {physical S : Finset (Fin n)} {x : Config W n}

def margin (W : ℕ) (q : ℝ) := W*(1-q)/3
def threshold (δ : ℝ) := (δ/48)^2

structure RoundScales (W : ℕ) (δ D q : ℝ) : Prop where
  width : 0<W
  log : 1 ≤ Real.log (2*(W:ℝ))
  positive : 0<δ
  bulk : q≤1-δ
  nonneg : 0≤q
  cost : 0≤D
  big : 12 ≤ margin W q
  small : D*(W:ℝ)*Real.log (2*(W:ℝ)) ≤ threshold δ * W * W

theorem roundScales_eventually (hδ : 0<δ) (hD : 0≤D) :
    ∀ᶠ W : ℕ in atTop, ∀ q, 0≤q → q≤1-δ → RoundScales W δ D q := by
  have hw : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun W : ℕ ↦ D * (Real.log (2*(W:ℝ))/W)) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (hw.const_mul_atTop (by norm_num : (0:ℝ)<2))).const_mul (D*2)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with W hW
    simp only [Function.comp_apply,id_eq]
    field_simp
  filter_upwards [eventually_gt_atTop 0,eventually_columnLog,hw.eventually_ge_atTop (36/δ),
    hl.eventually (gt_mem_nhds (show 0<threshold δ by unfold threshold; positivity))]
    with W hW hL hs h q hq hq'
  refine ⟨hW,hL,hδ,hq',hq,hD,?_,?_⟩
  · unfold margin
    linarith only [(div_le_iff₀ hδ).mp hs,mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α:=ℝ) W)]
  · rw [← mul_div_assoc] at h
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0<(W:ℝ))).mp h.le)
      (Nat.cast_nonneg (α:=ℝ) W)]

theorem RoundScales.threshold_le (h : RoundScales W δ D q) :
    threshold δ * W * W ≤ (margin W q/16)^2 := by
  unfold threshold margin
  rw [show (δ/48)^2*(W:ℝ)*W=(W*δ/48)^2 by ring]
  have := h.positive
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left h.bulk (Nat.cast_nonneg (α:=ℝ) W)]) _

theorem RoundScales.floor (h : RoundScales W δ D q) :
    (⌊margin W q⌋₊:ℝ) ≤ margin W q ∧ margin W q ≤ (⌊margin W q⌋₊:ℝ)+1 := by
  exact ⟨Nat.floor_le (by linarith [h.big]),(Nat.lt_floor_add_one _).le⟩

def roundEdge (P : Fin n → Fin n → Prop) [DecidableRel P] (S : Finset (Fin n))
    (q : ℝ) (x : Config W n) (i j : Fin n) : ℕ :=
  if i ∈ S ∧ j ∈ S ∧ P i j then
    ⌊margin W q⌋₊ + if S=univ then 0 else x.2 i j - x.2 j i
  else x.2 i j

omit [NeZero n] in
theorem roundEdge_balanced (hs : BandShape P physical) (hx : x∈carrier P W) (i j : Fin n) :
    roundEdge P S q x i j + (if S=univ then 0 else x.2 j i) =
      roundEdge P S q x j i + (if S=univ then 0 else x.2 i j) := by
  have he : (i∈S ∧ j∈S ∧ P i j) ↔ (j∈S ∧ i∈S ∧ P j i) :=
    ⟨fun h ↦ ⟨h.2.1,h.1,hs.symm h.2.2⟩,fun h ↦ ⟨h.2.1,h.1,hs.symm h.2.2⟩⟩
  unfold roundEdge
  simp only [← he]
  split
  · split <;> omega
  · next h =>
    split
    · next hu =>
      have hn : ¬P i j := fun hij ↦ h ⟨hu.symm ▸ mem_univ _,hu.symm ▸ mem_univ _,hij⟩
      rw [(mem_carrier.mp hx).2.2 i j hn,(mem_carrier.mp hx).2.2 j i (mt hs.symm hn)]
    · omega

def exteriorCost (P : Fin n → Fin n → Prop) [DecidableRel P] (S : Finset (Fin n))
    (e : Fin n → ℝ) (i : Fin n) := ∑ j ∈ univ \ S, if P i j then e j else 0

def rowBudget (P : Fin n → Fin n → Prop) [DecidableRel P] (physical S : Finset (Fin n))
    (W : ℕ) (e : Fin n → ℝ) (i : Fin n) :=
  exteriorCost P S e i + if i∈physical then (W:ℝ) else 0

omit [NeZero n] in
theorem rowBudget_sum (P : Fin n → Fin n → Prop) [DecidableRel P] (physical S : Finset (Fin n))
    (W : ℕ) (e : Fin n → ℝ) :
    ∑ i∈S, rowBudget P physical S W e i = boundaryCost P W physical S e := by
  simp only [rowBudget,exteriorCost,boundaryCost,edgeBoundary,sum_add_distrib,sum_filter,
    sum_product]
  have he : ∑ i∈S, (if i∈physical then (W:ℝ) else 0) = ((S∩physical).card:ℝ)*W := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  rw [he]

omit [NeZero n] in
theorem rowBudget_nonneg {e : Fin n → ℝ} (he : ∀ i, 0≤e i) (i : Fin n) :
    0 ≤ rowBudget P physical S W e i := by
  unfold rowBudget exteriorCost
  exact add_nonneg (sum_nonneg fun j _ ↦ by split; exact he _; exact le_rfl)
    (by split <;> positivity)

omit [NeZero n] in
theorem exterior_le_budget {e : Fin n → ℝ} (he : ∀ i, 0≤e i)
    {i j : Fin n} (hj : j∉S) (hp : P i j) :
    e j ≤ rowBudget P physical S W e i := by
  unfold rowBudget exteriorCost
  refine le_trans ?_ (le_add_of_nonneg_right (by split <;> positivity))
  have hm : j∈univ \ S := mem_sdiff.mpr ⟨mem_univ _,hj⟩
  simpa only [ite_eq_left hp] using single_le_sum (f:=fun j ↦ if P i j then e j else 0)
    (fun j _ ↦ by split; exact he _; exact le_rfl) hm

end NHBandPoisson.RevisedRing
