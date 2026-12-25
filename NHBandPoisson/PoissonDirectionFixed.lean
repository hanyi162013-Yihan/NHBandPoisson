module

public import NHBandPoisson.PoissonDirectionOpenMax

/-! The path direction estimate down to a fixed minimum number of
blocks. Reflection allows us to put the required one-sided buffer
on either side of the deleted row. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

/-- The buffer length depends only on the bulk disk. A path of at
least twice that length admits a direction with the required buffer
from every source, including a source at either physical endpoint. -/
theorem direction_open_fixed_exponential {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ c∈Ioc (0:ℝ) 1, ∃ b>0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, m ≤ n → (n:ℝ)≤Real.exp (b*W) → ∀ z∈bulk δ, ∀ i : Site W n,
      openMatrixLaw W n {X | ∃ a : Fin n, 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} ≤
        ENNReal.ofReal (Real.exp (-b*W)) := by
  obtain ⟨d,c,hc,b,hb,h⟩ := direction_open_marginal_exponential hδ hδ'
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨max 2 (2*d),le_max_left _ _,c,hc,b,hb,?_⟩
  filter_upwards [eventually_ge_atTop (K+2)] with W hW n hn hn' z hz i
  obtain ⟨k,rfl⟩ : ∃ k,W=k+2 := ⟨W-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have hw : ((k+2:ℕ):ℝ)=(k:ℝ)+2 := by push_cast; rfl
  rw [hw] at hn'
  have hm : (m:ℝ)≤Real.exp (b*((k:ℝ)+2)) :=
    (Nat.cast_le.mpr (Nat.le_succ m)).trans hn'
  have hs (j : Site (k+2) (m+1)) (hj : j.1.val+d≤m) :
      openMatrixLaw (k+2) (m+1) {X | ∃ a : Fin (m+1),
        1-c < directionEnergy z (revisedCoreOpenWindow j a z X)} ≤
      ENNReal.ofReal (Real.exp (-b*((k+2:ℕ):ℝ))) := by
    obtain ⟨hwide,ht⟩ := hK k (by omega) j.1 hj hm z hz
    rw [direction_open_max_eq_marginal k z j c hδ ⟨sq_nonneg _,hz⟩ hwide,hw]
    exact ht
  by_cases hi : i.1.val+d≤m
  · exact hs i hi
  rw [direction_open_max_reverse]
  apply hs
  simp only [Fin.val_rev]
  omega

theorem direction_fixed_power {b : ℝ} (hb : 0 < b) (K : ℕ) :
    ∀ᶠ W : ℕ in atTop, (W:ℝ)^2 ≤ Real.exp (b*W) ∧ Real.exp (-b*W) ≤ 1/(W:ℝ)^K := by
  have hpoly (k : ℕ) : ∀ᶠ W : ℕ in atTop, (W:ℝ)^k≤Real.exp (b*W) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      ((direction_exp_rate k hb 1).eventually_lt_const zero_lt_one)] with W hW
    rw [one_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at hW
    exact hW.le

  filter_upwards [eventually_gt_atTop 0,hpoly 2,hpoly K] with W hw h₂ hK
  refine ⟨h₂,?_⟩
  rw [neg_mul,Real.exp_neg,one_div]
  exact inv_anti₀ (by positivity) hK

/-- The margin and the fixed length cutoff both work at every polynomial order. -/
theorem direction_open_fixed_regularity {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ c ∈ Ioc (0:ℝ) 1, ∀ K : ℕ, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, m ≤ n → n ≤ W^2 → ∀ z ∈ bulk δ, ∀ i : Site W n,
      openMatrixLaw W n {X | ∃ a : Fin n, 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} ≤
        ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨m,hm,c,hc,b,hb,h⟩ := direction_open_fixed_exponential hδ hδ'
  refine ⟨m,hm,c,hc,fun K ↦ ?_⟩
  filter_upwards [h,direction_fixed_power hb K] with W ht hp n hn hn' z hz i
  have hnW : (n:ℝ) ≤ (W:ℝ)^2 := by exact_mod_cast hn'
  exact (ht n hn (hnW.trans hp.1) z hz i).trans (ENNReal.ofReal_le_ofReal hp.2)

end NHBandPoisson
