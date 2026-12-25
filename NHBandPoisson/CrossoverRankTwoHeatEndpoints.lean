module

public import NHBandPoisson.CrossoverCompactPrefactorEndpoints

/-! The first three energy levels of the rank-two heat peak, with a
uniform bound on the remaining parity modes. -/

@[expose] public noncomputable section

open Filter
open scoped Topology BigOperators

namespace NHBandPoisson

private instance : DecidableEq CrossoverRankTwoHeatIndex :=
  inferInstanceAs (DecidableEq {p : ℤ×ℤ // 0<p.1 ∧ (p.1+p.2)%2=1})

private def rankTwoIndex (x y : ℤ) (h : 0<x ∧ (x+y)%2=1) : CrossoverRankTwoHeatIndex :=
  ⟨(x,y),h⟩

private def rankTwoLowModes : Finset CrossoverRankTwoHeatIndex := by
  exact {rankTwoIndex 1 0 (by decide),rankTwoIndex 1 2 (by decide),rankTwoIndex 1 (-2) (by decide),
    rankTwoIndex 2 1 (by decide),rankTwoIndex 2 (-1) (by decide),rankTwoIndex 3 0 (by decide)}

private def rankTwoEnergy (p : CrossoverRankTwoHeatIndex) : ℝ :=
  (((p.val.1:ℝ)^2+(p.val.2:ℝ)^2)-1)/4

private def rankTwoTerm (t : ℝ) (p : CrossoverRankTwoHeatIndex) : ℝ :=
  (p.val.1:ℝ)^2*Real.exp (-t*rankTwoEnergy p)

private theorem rankTwoEnergy_ge_three {p : CrossoverRankTwoHeatIndex} (hp : p∉rankTwoLowModes) :
    3≤rankTwoEnergy p := by
  rcases p with ⟨⟨x,y⟩,hx,hy⟩
  change 0<x at hx
  change (x+y)%2=1 at hy
  suffices h : (13:ℤ)≤x^2+y^2 by
    have hh : (13:ℝ)≤(x:ℝ)^2+(y:ℝ)^2 := by exact_mod_cast h
    unfold rankTwoEnergy
    dsimp
    linarith
  by_contra! ht
  have hxl : 1≤x := by omega
  have hxr : x≤3 := by
    by_contra! h
    nlinarith [sq_nonneg y,mul_nonneg (show 0≤x-4 by omega) (show 0≤x+4 by omega)]
  have hyr : y≤3 := by
    by_contra! h
    nlinarith [sq_nonneg x,mul_nonneg (show 0≤y-4 by omega) (show 0≤y+4 by omega)]
  have hyl : -3≤y := by
    by_contra! h
    nlinarith [sq_nonneg x,mul_nonneg (show 0≤ -y-4 by omega) (show 0≤ -y+4 by omega)]
  interval_cases x <;> interval_cases y <;> first | omega | norm_num at ht hy
  all_goals
    apply hp
    unfold rankTwoLowModes
    solve_by_elim (maxDepth := 10) only [Or.inl,Or.inr,rfl]

private theorem rankTwoTerm_sum_low (t : ℝ) :
    ∑ p ∈ rankTwoLowModes,rankTwoTerm t p = 1+10*Real.exp (-t)+9*Real.exp (-2*t) := by
  unfold rankTwoLowModes
  repeat rw [Finset.sum_insert (by decide +kernel)]
  rw [Finset.sum_singleton]
  norm_num [rankTwoIndex,rankTwoTerm,rankTwoEnergy]
  ring_nf

private theorem rankTwoTerm_mode (t : ℝ) (a : GinibreWeylMode 2) :
    rankTwoTerm t (crossoverRankTwoHeatIndexEquiv a)=
      ginibreWeylModeDimension a^2*Real.exp (-t*ginibreWeylModeEnergy a) := by
  rw [ginibreWeylModeDimension_rankTwo,ginibreWeylModeEnergy_rankTwo]
  rfl

private theorem summable_rankTwoTerm {t : ℝ} (ht : 0<t) : Summable (rankTwoTerm t) := by
  apply (crossoverRankTwoHeatIndexEquiv.summable_iff).mp
  change Summable (fun a ↦ rankTwoTerm t (crossoverRankTwoHeatIndexEquiv a))
  simpa only [rankTwoTerm_mode] using summable_ginibreWeylModeDimension_sq_mul_heat 2 t ht

private theorem tsum_rankTwoTerm (t : ℝ) : ∑' p,rankTwoTerm t p=ginibreUnitarySpectralHeatPeak 2 t := by
  rw [← crossoverRankTwoHeatIndexEquiv.tsum_eq (rankTwoTerm t)]
  simp only [rankTwoTerm_mode,ginibreUnitarySpectralHeatPeak]

theorem ginibreUnitarySpectralHeatPeak_rankTwo_expansion {t : ℝ} (ht : 1≤t) :
    let R := ginibreUnitarySpectralHeatPeak 2 t-(1+10*Real.exp (-t)+9*Real.exp (-2*t))
    0≤R ∧ R≤ginibreUnitarySpectralHeatPeak 2 1*Real.exp (-3*(t-1)) := by
  classical
  intro R
  let S := rankTwoLowModes
  let f (p : CrossoverRankTwoHeatIndex) := if p∈S then rankTwoTerm t p else 0
  have hs := summable_rankTwoTerm (zero_lt_one.trans_le ht)
  have hf : HasSum f (∑ p ∈ S, rankTwoTerm t p) := by
    have h : HasSum f (∑ p ∈ S, f p) := hasSum_sum_of_ne_finset_zero (fun _ hp ↦ ite_eq_right hp)
    rwa [Finset.sum_congr rfl (fun i hi ↦ show f i=rankTwoTerm t i from ite_eq_left hi)] at h
  have hR : ∑' p,(rankTwoTerm t p-f p)=R := by
    rw [hs.tsum_sub hf.summable,tsum_rankTwoTerm,hf.tsum_eq,rankTwoTerm_sum_low]
  have hNon (p) : 0≤rankTwoTerm t p-f p := by
    by_cases h : p∈S
    · simp [f,h]
    · simp only [f,ite_eq_right h,sub_zero]; dsimp [rankTwoTerm]; positivity
  have hDom (p) : rankTwoTerm t p-f p≤rankTwoTerm 1 p*Real.exp (-3*(t-1)) := by
    by_cases h : p∈S
    · simp only [f,ite_eq_left h,sub_self]; dsimp [rankTwoTerm]; positivity
    · simp only [f,ite_eq_right h,sub_zero,rankTwoTerm,mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (rankTwoEnergy_ge_three h))]
  rw [← hR]
  refine ⟨tsum_nonneg hNon,?_⟩
  have h := (hs.sub hf.summable).tsum_le_tsum hDom ((summable_rankTwoTerm zero_lt_one).mul_right _)
  simpa only [tsum_mul_right,tsum_rankTwoTerm] using h

theorem ginibreFlatCompactVolumeConstant_two :
    ginibreFlatCompactVolumeConstant 2=(2*Real.pi)⁻¹^3 := by
  have hp : 0<2*Real.pi := by positivity
  have hL : ginibreFlatLogFactorialConstant 2=0 := by
    norm_num [ginibreFlatLogFactorialConstant,Finset.sum_range_succ]
  unfold ginibreFlatCompactVolumeConstant
  rw [hL]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*(2+1)/2=3 by norm_num,zero_sub]
  rw [Real.exp_neg,show (3:ℝ)*Real.log (2*Real.pi)=Real.log ((2*Real.pi)^3) by rw [Real.log_pow]; norm_num,
    Real.exp_log (pow_pos hp 3),inv_pow]

theorem tendsto_crossoverRankTwoHeatSum_scaled_zero :
    Tendsto (fun T : ℝ ↦ T^2/(2*Real.pi)*crossoverRankTwoHeatSum T) (𝓝[>] 0) (𝓝 1) := by
  have hτ : Tendsto (fun T : ℝ ↦ 2*T/3) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h := ((tendsto_id.mono_left (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ))≤𝓝 0)).const_mul 2).div_const 3
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with T (hT : 0<T)
      change 0<2*T/3
      positivity
  have h := Complex.continuous_re.continuousAt.tendsto.comp ((tendsto_crossoverCompactPrefactor_zero 2).comp hτ)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0<T)
  change (crossoverCompactPrefactor 2 (2*T/3) (ginibreFlatCompactVolumeConstant 2)).re=_
  rw [ginibreFlatCompactVolumeConstant_two,crossoverCompactPrefactor_rankTwo _ (by positivity)]
  simp only [show crossoverBrownianTime (2*T/3)=T by unfold crossoverBrownianTime; ring,Complex.ofReal_re]

theorem crossoverCompactPrefactor_rankTwo_expansion {τ : ℝ} (hτ : 0<τ) (hT : 1≤crossoverBrownianTime τ) :
    let T := crossoverBrownianTime τ
    ∃ R : ℝ, 0≤R ∧ R≤ginibreUnitarySpectralHeatPeak 2 1*Real.exp (-3*(T-1)) ∧
      crossoverCompactPrefactor 2 τ ((2*Real.pi)⁻¹^3)=
        ((T^2/(2*Real.pi)*Real.exp (-T/4)*(1+10*Real.exp (-T)+9*Real.exp (-2*T)+R):ℝ):ℂ) := by
  intro T
  let A := 1+10*Real.exp (-T)+9*Real.exp (-2*T)
  obtain ⟨h₁,h₂⟩ := ginibreUnitarySpectralHeatPeak_rankTwo_expansion hT
  refine ⟨ginibreUnitarySpectralHeatPeak 2 T-A,h₁,h₂,?_⟩
  rw [crossoverCompactPrefactor_rankTwo _ hτ,← ginibreUnitarySpectralHeatPeak_rankTwo_parity]
  apply Complex.ofReal_injective.eq_iff.mpr
  change T^2/(2*Real.pi)*(Real.exp (-T/4)*ginibreUnitarySpectralHeatPeak 2 T)=
    (T^2/(2*Real.pi)*Real.exp (-T/4))*(A+(ginibreUnitarySpectralHeatPeak 2 T-A))
  ring

end NHBandPoisson
