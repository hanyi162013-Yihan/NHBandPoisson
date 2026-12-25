module

public import NHBandPoisson.PoissonDirectionOpenExponential
public import NHBandPoisson.PoissonDirectionReverse

/-! Equation (6.5) on an ordinary path. Read the simultaneous event
from the marginal law of the mass increments and use reflection for
sources near the right boundary. The threshold is independent of the
requested inverse power of the bandwidth. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W n : ℕ}

theorem measurableSet_direction_open_max (i : Site W n) (z : ℂ) (c : ℝ) :
    MeasurableSet {X | ∃ a : Fin n, 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun a ↦ measurableSet_lt measurable_const
    ((measurable_directionEnergy z).comp
      (measurable_directionColumn (Function.Embedding.refl _) i a z))

/-- The exceptional event is the entire marginal event, with no extra
union bound over observation blocks. -/
theorem direction_open_max_eq_marginal (k : ℕ) (z : ℂ) (i : Site (k+2) (n+1))
    (c : ℝ) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2 ∈ Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) :
    openMatrixLaw (k+2) (n+1)
      {X | ∃ a : Fin (n+1), 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} =
      growingDensityPinnedMarginalMeasure k i.1 (‖z‖^2) (directionBad n (‖z‖^2) c) := by
  let S := {X | ∃ a : Fin (n+1), 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)}
  let A := directionBad n (‖z‖^2) c
  have hS : MeasurableSet S := measurableSet_direction_open_max i z c
  have hA : MeasurableSet A := measurableSet_directionBad _ _ _
  rw [← lintegral_indicator_one hA,← lintegral_indicator_one hS,
    ← probeKernelIncrement_law k z i.1 i.2 hδ hq hWide (measurable_one.indicator hA)]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr (ae_directionWindow_margin (by omega : 0<k+2) z i)] with X h
  have he : X∈S ↔ openKernelLogMassIncrements (pinnedRowCandidate X z i)∈A := by
    apply exists_congr
    intro a
    rw [h]
    exact sub_lt_comm
  by_cases hx : X∈S
  · rw [indicator_of_mem hx,indicator_of_mem (he.mp hx)]
    rfl
  rw [indicator_of_notMem hx,indicator_of_notMem (mt he.mpr hx)]

theorem direction_open_max_reverse (i : Site W n) (z : ℂ) (c : ℝ) :
    openMatrixLaw W n {X | ∃ a : Fin n, 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} =
    openMatrixLaw W n {X | ∃ a : Fin n, 1-c < directionEnergy z
      (revisedCoreOpenWindow (i.1.rev,i.2) a z X)} := by
  rw [← (directionReverse_law W n).measure_preimage
    (measurableSet_direction_open_max i z c).nullMeasurableSet]
  congr 1
  ext X
  simp only [mem_preimage,mem_ofPred_eq,directionReverse_energy]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a.rev,ha⟩
  rintro ⟨a,ha⟩
  exact ⟨a.rev,by rw [Fin.rev_rev]; exact ha⟩

/-- First estimate of (C.2), including sources and observation blocks
at either endpoint. The allowed length can grow exponentially in W. -/
theorem direction_open_max_exponential {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ c∈Ioc (0:ℝ) 1, ∃ b>0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, W≤n → (n:ℝ)≤Real.exp (b*W) → ∀ z∈bulk δ, ∀ i : Site W n,
      openMatrixLaw W n {X | ∃ a : Fin n, 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} ≤
        ENNReal.ofReal (Real.exp (-b*W)) := by
  obtain ⟨d,c,hc,b,hb,h⟩ := direction_open_marginal_exponential hδ hδ'
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨c,hc,b,hb,?_⟩
  filter_upwards [eventually_ge_atTop (K+2*d+3)] with W hW n hn hn' z hz i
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

/-- Equation (6.5), ordinary path. A single positive threshold works for
all fixed powers K and all choices of source, uniformly in the bulk. -/
theorem direction_open_max_regularity {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ c∈Ioc (0:ℝ) 1, ∀ K : ℕ, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, W≤n → n≤W^2 → ∀ z∈bulk δ, ∀ i : Site W n,
      openMatrixLaw W n {X | ∃ a : Fin n, 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} ≤
        ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨c,hc,b,hb,h⟩ := direction_open_max_exponential hδ hδ'
  refine ⟨c,hc,fun K ↦ ?_⟩
  have hpoly (k : ℕ) : ∀ᶠ W : ℕ in atTop, (W:ℝ)^k≤Real.exp (b*W) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      ((direction_exp_rate k hb 1).eventually_lt_const zero_lt_one)] with W hW
    rw [one_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at hW
    exact hW.le
  filter_upwards [h,eventually_gt_atTop 0,hpoly 2,hpoly K] with W ht hw h₂ hK n hn hn' z hz i
  have hnW : (n:ℝ)≤(W:ℝ)^2 := by exact_mod_cast hn'
  refine (ht n hn (hnW.trans h₂) z hz i).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [neg_mul,Real.exp_neg,one_div]
  exact inv_anti₀ (by positivity) hK

end NHBandPoisson
