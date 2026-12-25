module

public import NHBandPoisson.GinibreFlatNormalizationStirling
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The exact factorial remainders in the two complete-profile
normalizers have reciprocal critical limits. -/

@[expose] public noncomputable section

open Filter
open scoped Topology BigOperators

namespace NHBandPoisson

private theorem inv_ginibreStirlingLogError_lower {n : ℕ} (hn : 0<n) :
    (12*((n:ℝ)+1))⁻¹≤ginibreStirlingLogError n := by
  let f (m : ℕ) := Real.log (Stirling.stirlingSeq m)
  let b (m : ℕ) := (12*((m:ℝ)+1))⁻¹
  have hStep (m : ℕ) (hm : 0<m) : b m-b (m+1)≤f m-f (m+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have h := Stirling.log_stirlingSeq_sdiff_hasSum j
    have hFirst := h.summable.le_tsum 0 (fun m _ ↦ by positivity)
    rw [h.tsum_eq] at hFirst
    have hOne : (1:ℝ)/(3*(2*((j:ℝ)+1)+1)^2)≤f (j+1)-f (j+1+1) := by
      norm_num [Nat.cast_succ,one_div,mul_pow] at hFirst
      simpa [f,one_div,mul_pow,mul_comm] using hFirst
    have hDiff : b (j+1)-b (j+1+1)=1/(12*((j:ℝ)+2)*((j:ℝ)+3)) := by
      dsimp only [b]
      push_cast
      field_simp
      ring
    rw [hDiff]
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_).trans hOne
    nlinarith only [show 0≤(j:ℝ) by positivity]
  have hSum (m : ℕ) : b n-b (n+m)≤f n-f (n+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ]
      have h := hStep (n+m) (by omega)
      linarith only [h,ih]
  have hBase : Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (n+m)))
      atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have h := (Real.continuousAt_log (x:=Real.sqrt Real.pi) (by positivity)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n))
    simpa only [Function.comp_def,Nat.add_comm] using h
  have hN : Tendsto (fun m : ℕ ↦ ((n+m:ℕ):ℝ)+1) atTop atTop := by
    have hNat : Tendsto (fun m : ℕ ↦ n+m) atTop atTop := tendsto_atTop_mono (fun m ↦ Nat.le_add_left _ _) tendsto_id
    refine tendsto_atTop_mono (fun m ↦ ?_) (tendsto_natCast_atTop_atTop.comp hNat)
    change ((n+m:ℕ):ℝ)≤((n+m:ℕ):ℝ)+1
    linarith
  have hB : Tendsto (fun m : ℕ ↦ b (n+m)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hN).const_mul (12:ℝ)⁻¹
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    change (12:ℝ)⁻¹*(((n+m:ℕ):ℝ)+1)⁻¹=(12*(((n+m:ℕ):ℝ)+1))⁻¹
    rw [mul_inv_rev,mul_comm]
  have h := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hB) (tendsto_const_nhds.sub hBase)
    (.of_forall hSum)
  simpa only [b,f,sub_zero,ginibreStirlingLogError] using h

theorem tendsto_nat_mul_ginibreStirlingLogError :
    Tendsto (fun n : ℕ ↦ (n:ℝ)*ginibreStirlingLogError n) atTop (𝓝 (1/12)) := by
  have hAt : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ by linarith) tendsto_natCast_atTop_atTop
  have hLow : Tendsto (fun n : ℕ ↦ (n:ℝ)*(12*((n:ℝ)+1))⁻¹) atTop (𝓝 (1/12)) := by
    have h := ((tendsto_inv_atTop_zero.comp hAt).const_sub 1).const_mul (1/12)
    simp only [sub_zero,mul_one] at h
    refine h.congr fun n ↦ ?_
    change (1/12:ℝ)*(1-((n:ℝ)+1)⁻¹)=(n:ℝ)*(12*((n:ℝ)+1))⁻¹
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_le_mul_of_nonneg_left (inv_ginibreStirlingLogError_lower hn) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    refine (mul_le_mul_of_nonneg_left (ginibreStirlingLogError_bounds hn).2 (Nat.cast_nonneg _)).trans_eq ?_
    field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']

private theorem ginibreShiftedFactorialLogError_succ {n : ℕ} (hn : 0<n) (j : ℕ) :
    ginibreShiftedFactorialLogError n (j+1)=ginibreShiftedFactorialLogError n j+
      Real.log (1+((j:ℝ)+1)/n) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have h : (((n+j+1:ℕ):ℝ))/(n:ℝ)=1+((j:ℝ)+1)/n := by
    push_cast
    field_simp
    ring
  have hlog : Real.log ((n+j+1:ℕ):ℝ)=Real.log n+Real.log (1+((j:ℝ)+1)/n) := by
    rw [← h,Real.log_div (by positivity) hn'.ne']
    ring
  unfold ginibreShiftedFactorialLogError
  rw [Nat.add_succ,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),hlog]
  push_cast
  ring

theorem tendsto_nat_mul_ginibreShiftedFactorialLogError (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)*ginibreShiftedFactorialLogError n j) atTop
      (𝓝 ((j:ℝ)*((j:ℝ)+1)/2)) := by
  induction j with
  | zero => simp [ginibreShiftedFactorialLogError]
  | succ j ih =>
    have h := ih.add ((Real.tendsto_mul_log_one_add_div_atTop ((j:ℝ)+1)).comp tendsto_natCast_atTop_atTop)
    rw [show (j:ℝ)*((j:ℝ)+1)/2+((j:ℝ)+1)=(j.succ:ℝ)*((j.succ:ℝ)+1)/2 by push_cast; ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change (n:ℝ)*ginibreShiftedFactorialLogError n j+
        (n:ℝ)*Real.log (1+((j:ℝ)+1)/n)=(n:ℝ)*ginibreShiftedFactorialLogError n (j+1)
    rw [ginibreShiftedFactorialLogError_succ hn,mul_add]

theorem tendsto_nat_mul_ginibreFlatLogFactorialError (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)*ginibreFlatLogFactorialError n k) atTop
      (𝓝 ((2*(k:ℝ)^3-(k:ℝ))/12)) := by
  have hSum : (∑ j ∈ Finset.range k,((1/12:ℝ)+(j:ℝ)*((j:ℝ)+1)/2))=
      (2*(k:ℝ)^3-(k:ℝ))/12 := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring
  rw [← hSum]
  have h := tendsto_finsetSum (Finset.range k) fun j _ ↦
    tendsto_nat_mul_ginibreStirlingLogError.add (tendsto_nat_mul_ginibreShiftedFactorialLogError j)
  refine h.congr fun n ↦ ?_
  unfold ginibreFlatLogFactorialError
  simp only [Finset.mul_sum,mul_add]

theorem tendsto_crossoverFlatCompactStirlingCorrection (k : ℕ) (L W : ℕ→ℕ)
    (hL : ∀ᶠ n in atTop,0<L n) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun n ↦ (L n:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ginibreFlatLogFactorialError (W n*L n) k-
      (L n:ℝ)*ginibreFlatLogFactorialError (W n) k) atTop (𝓝 (-τ*(2*(k:ℝ)^3-k)/12)) := by
  let c := (2*(k:ℝ)^3-k)/12
  have hWL : Tendsto (fun n ↦ W n*L n) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ hW
    exact hL.mono fun n hn ↦ Nat.le_mul_of_pos_right _ hn
  have hError : Tendsto (fun n ↦ ginibreFlatLogFactorialError n k) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop)).const_mul ((k:ℝ)*((k:ℝ)^2+1))
    simp only [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · exact (eventually_gt_atTop (0:ℕ)).mono fun n hn ↦ (ginibreFlatLogFactorialError_bounds hn k).1
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simpa only [Function.comp_apply,div_eq_mul_inv] using (ginibreFlatLogFactorialError_bounds hn k).2
  have hMain : Tendsto (fun n ↦ (L n:ℝ)*ginibreFlatLogFactorialError (W n) k) atTop (𝓝 (τ*c)) := by
    refine (hRatio.mul ((tendsto_nat_mul_ginibreFlatLogFactorialError k).comp hW)).congr' ?_
    filter_upwards [hW.eventually (eventually_gt_atTop (0:ℕ))] with n hn
    change (L n:ℝ)/(W n:ℝ)*((W n:ℝ)*ginibreFlatLogFactorialError (W n) k)=_
    rw [← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hlim := (hError.comp hWL).sub hMain
  rw [zero_sub,show -(τ*c)=-τ*(2*(k:ℝ)^3-k)/12 by unfold c; ring] at hlim
  exact hlim

theorem tendsto_crossoverCenterStirlingCorrections_cancel (k : ℕ) (L W : ℕ→ℕ)
    (hL : ∀ᶠ n in atTop,0<L n) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun n ↦ (L n:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let N n := W n-k
    Tendsto (fun n ↦ ((L n:ℝ)*ginibreFlatLogFactorialError (W n) k-
      ginibreFlatLogFactorialError (W n*L n) k)+
      (ginibreFlatLogFactorialError (N n*L n) k-(L n:ℝ)*ginibreFlatLogFactorialError (N n) k))
      atTop (𝓝 0) := by
  intro N
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun j ↦ ?_
    filter_upwards [hW.eventually_ge_atTop (j+k)] with n hn
    exact Nat.le_sub_of_add_le hn
  have hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hFrac : Tendsto (fun n ↦ 1-(k:ℝ)*(W n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero,mul_zero,Function.comp_apply] using
      ((tendsto_inv_atTop_zero.comp hWidth).const_mul (k:ℝ)).const_sub 1
  have hRatioN : Tendsto (fun n ↦ (L n:ℝ)/(N n:ℝ)) atTop (𝓝 τ) := by
    have h := hRatio.div hFrac one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hW.eventually_gt_atTop k] with n hn
    have hw : (W n:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.zero_le k |>.trans_lt hn).ne'
    change ((L n:ℝ)/(W n:ℝ))/(1-(k:ℝ)*(W n:ℝ)⁻¹) = (L n:ℝ)/((W n-k:ℕ):ℝ)
    rw [Nat.cast_sub hn.le,div_div]
    congr 1
    rw [mul_sub,mul_one]
    field_simp [hw]
  have h₁ := tendsto_crossoverFlatCompactStirlingCorrection k L W hL hW hRatio
  have h₂ := tendsto_crossoverFlatCompactStirlingCorrection k L N hL hN hRatioN
  simpa only [neg_sub,neg_add_cancel] using h₁.neg.add h₂

end NHBandPoisson
