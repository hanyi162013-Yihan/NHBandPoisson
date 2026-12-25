module

public import NHBandPoisson.BalancedOpenPathPartition
public import NHBandPoisson.SingleCutScale
public import NHBandPoisson.PoissonGrowingWindowScale

/-! Balanced consecutive pieces have equal limiting proportions
and evenly spaced limiting starting locations. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_ringBlockCount_atTop_of_poissonScale (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    Tendsto L atTop atTop := by
  obtain ⟨hTop,_,hSmall⟩ := poissonCollarBlocks_singleCut_scale (a:=1) zero_lt_one W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale)
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [hTop.eventually_ge_atTop m,hSmall] with n hm hn
  omega

namespace OpenPathPartition

theorem minimumLength_of_le {L a b : ℕ} (P : OpenPathPartition L) (hab : a≤b)
    (hP : P.minimumLength b) :
    P.minimumLength a := by
  induction P with
  | single L => exact hab.trans hP
  | split L P ih => exact ⟨hab.trans hP.1,ih hP.2⟩

theorem eventually_balancedPath_minimumLength (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (k ell : ℕ) :
    ∀ᶠ n in atTop,(balancedPath (L n) k).minimumLength ell := by
  filter_upwards [hL.eventually_ge_atTop (ell*(k+1))] with n hn
  exact (balancedPath (L n) k).minimumLength_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr hn)
    (balancedPath_minimumLength (L n) k)

theorem tendsto_remainder_div_blockCount (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (k : ℕ) :
    Tendsto (fun n ↦ ((L n%(k+1):ℕ):ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n ↦ (L n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)
  have hU : Tendsto (fun n ↦ (k+1:ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (k+1:ℝ)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hU
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (Nat.mod_lt (L n) (Nat.succ_pos k)).le

theorem tendsto_quotient_div_blockCount (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (k : ℕ) :
    Tendsto (fun n ↦ ((L n/(k+1):ℕ):ℝ)/(L n:ℝ)) atTop (𝓝 (1/(k+1:ℝ))) := by
  have hRem := tendsto_remainder_div_blockCount L hL k
  have hAlt : Tendsto (fun n ↦ (1-((L n%(k+1):ℕ):ℝ)/(L n:ℝ))/(k+1:ℝ)) atTop
      (𝓝 (1/(k+1:ℝ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hRem).div_const (k+1:ℝ)
  apply hAlt.congr'
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have hL' : (0:ℝ)<L n := by exact_mod_cast Nat.succ_le_iff.mp hn
  have hk : 0<(k+1:ℝ) := by positivity
  have hSplit : (k+1:ℝ)*((L n/(k+1):ℕ):ℝ)+(L n%(k+1):ℕ)=L n := by
    exact_mod_cast Nat.div_add_mod (L n) (k+1)
  apply (div_eq_iff hk.ne').mpr
  calc
    _=((L n:ℝ)-((L n%(k+1):ℕ):ℝ))/(L n:ℝ) := by rw [sub_div,div_self hL'.ne']
    _=((k+1:ℝ)*((L n/(k+1):ℕ):ℝ))/(L n:ℝ) := by
      congr 1
      linarith only [hSplit]
    _=_ := by rw [mul_comm (k+1:ℝ),← div_mul_eq_mul_div]

theorem tendsto_balancedPath_leafProportion (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (k : ℕ)
    (i : Fin (k+1)) :
    Tendsto (fun n ↦ ((balancedPath (L n) k).leafLength (balancedPathLeafEquiv (L n) k i):ℝ)/(L n:ℝ))
      atTop (𝓝 (1/(k+1:ℝ))) := by
  have hQ := tendsto_quotient_div_blockCount L hL k
  have hR := tendsto_remainder_div_blockCount L hL k
  by_cases hi : i.val=k
  · have h := hQ.add hR
    rw [add_zero] at h
    apply h.congr
    intro n
    rw [balancedPath_leafLength,ite_eq_left hi,Nat.cast_add,add_div]
  · apply hQ.congr
    intro n
    rw [balancedPath_leafLength,ite_eq_right hi,add_zero]

theorem tendsto_balancedPath_leafStartRatio (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (k : ℕ)
    (i : Fin (k+1)) :
    Tendsto (fun n ↦ ((balancedPath (L n) k).leafStart (balancedPathLeafEquiv (L n) k i):ℝ)/(L n:ℝ))
      atTop (𝓝 ((i.val:ℝ)/(k+1:ℝ))) := by
  have h := (tendsto_quotient_div_blockCount L hL k).const_mul (i.val:ℝ)
  rw [mul_one_div] at h
  apply h.congr
  intro n
  rw [balancedPath_leafStart,Nat.cast_mul,mul_div_assoc]

end OpenPathPartition

end NHBandPoisson
