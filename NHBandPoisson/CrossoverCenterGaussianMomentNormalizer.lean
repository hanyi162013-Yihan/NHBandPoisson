module

public import NHBandPoisson.CenteredExponentialFifthMoment
public import NHBandPoisson.GinibreDenseCalibration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The complementary Gaussian determinant moments contribute
the exponential that cancels the center edge determinant exponent. -/

@[expose] public noncomputable section

open Filter
open scoped Topology BigOperators

namespace NHBandPoisson

def crossoverCenterGaussianMomentLogRatio (k d : ℕ) (N : ℝ) : ℝ :=
  ∑ j : Fin k, ∑ i ∈ Finset.range d, -Real.log (1-((k:ℝ)-(j.val:ℝ)+(i:ℝ))/N)

private theorem center_sum_range_real_indices (d : ℕ) :
    (∑ i ∈ Finset.range d,(i:ℝ))=(d:ℝ)*((d:ℝ)-1)/2 := by
  induction d with
  | zero => norm_num
  | succ d ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

set_option maxHeartbeats 6200000 in
theorem abs_crossoverCenterGaussianMomentLogRatio_sub_le
    (k d : ℕ) {N : ℝ} (hN : 0<N) (hHalf : ((k:ℝ)+d)/N≤1/2) :
    |crossoverCenterGaussianMomentLogRatio k d N-
        (k:ℝ)*((d:ℝ)^2/N-(d:ℝ)/N)/2|≤
      (k:ℝ)*(2*((d:ℝ)*(((k:ℝ)+d)/N))*(((k:ℝ)+d)/N)+(k:ℝ)*((d:ℝ)/N)) := by
  let q := ((k:ℝ)+d)/N
  let u (j : Fin k) (i : ℕ) := ((k:ℝ)-(j.val:ℝ)+(i:ℝ))/N
  have hq₀ : 0≤q := div_nonneg (by positivity) hN.le
  have hLinear : (∑ _j : Fin k,∑ i ∈ Finset.range d,(i:ℝ)/N)=
      (k:ℝ)*((d:ℝ)^2/N-(d:ℝ)/N)/2 := by
    rw [← Finset.sum_div,center_sum_range_real_indices]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hPoint (j : Fin k) (i : ℕ) (hi : i∈Finset.range d) : |-Real.log (1-u j i)-(i:ℝ)/N|≤2*q^2+(k:ℝ)/N := by
    have hj : (j.val:ℝ)≤k := by exact_mod_cast j.isLt.le
    have hj₀ : 0≤(j.val:ℝ) := Nat.cast_nonneg _
    have hi₀ : 0≤(i:ℝ) := Nat.cast_nonneg _
    have hid : (i:ℝ)≤d := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hu₀ : 0≤u j i := div_nonneg (by linarith only [hj,hi₀]) hN.le
    have hu₁ : u j i≤q := div_le_div_of_nonneg_right (by linarith only [hid,hj₀]) hN.le
    have hLog := abs_log_one_sub_add_le_two_sq (x:=u j i)
      (by rw [abs_of_nonneg hu₀]; exact hu₁.trans hHalf)
    have hBounds : 0≤u j i-(i:ℝ)/N ∧ u j i-(i:ℝ)/N≤(k:ℝ)/N := by
      change 0≤((k:ℝ)-(j.val:ℝ)+(i:ℝ))/N-(i:ℝ)/N ∧ _≤_
      rw [← sub_div]
      constructor
      · exact div_nonneg (by linarith only [hj]) hN.le
      · exact div_le_div_of_nonneg_right (by linarith only [hj₀]) hN.le
    rw [show -Real.log (1-u j i)-(i:ℝ)/N=
      -(Real.log (1-u j i)+u j i)+(u j i-(i:ℝ)/N) by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_neg,abs_of_nonneg hBounds.1]
      exact add_le_add (hLog.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₀ hu₁ 2) (by norm_num))) hBounds.2)
  rw [← hLinear]
  unfold crossoverCenterGaussianMomentLogRatio
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin k,∑ i ∈ Finset.range d,|-Real.log (1-u j i)-(i:ℝ)/N| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j : Fin k,∑ _i ∈ Finset.range d,(2*q^2+(k:ℝ)/N) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum (hPoint j)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Finset.card_range,nsmul_eq_mul]
      change (k:ℝ)*((d:ℝ)*(2*q^2+(k:ℝ)/N))=(k:ℝ)*(2*((d:ℝ)*q)*q+(k:ℝ)*((d:ℝ)/N))
      ring

set_option maxHeartbeats 7500000 in
theorem tendsto_crossoverCenterGaussianMomentLogRatio
    (k : ℕ) (d : ℕ→ℕ) (N : ℕ→ℝ) (hN : ∀ n,0<N n)
    (hWide : Tendsto N atTop atTop)
    {τ : ℝ} (hD : Tendsto (fun n ↦ (d n:ℝ)/N n) atTop (𝓝 0))
    (hD₂ : Tendsto (fun n ↦ (d n:ℝ)^2/N n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ crossoverCenterGaussianMomentLogRatio k (d n) (N n))
      atTop (𝓝 ((k:ℝ)*τ/2)) := by
  let q n := ((k:ℝ)+d n)/N n
  let a n := (k:ℝ)*((d n:ℝ)^2/N n-(d n:ℝ)/N n)/2
  let f n := crossoverCenterGaussianMomentLogRatio k (d n) (N n)
  have hk : Tendsto (fun n ↦ (k:ℝ)/N n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hWide).const_mul (k:ℝ)
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa only [q,add_div,add_zero] using hk.add hD
  have hqd : Tendsto (fun n ↦ (d n:ℝ)*q n) atTop (𝓝 τ) := by
    have h := (hD.const_mul (k:ℝ)).add hD₂
    simp only [mul_zero,zero_add] at h
    refine h.congr fun n ↦ ?_
    unfold q
    ring
  have hRate : Tendsto (fun n ↦ (k:ℝ)*(2*((d n:ℝ)*q n)*q n+(k:ℝ)*((d n:ℝ)/N n))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      (((hqd.const_mul 2).mul hq).add (hD.const_mul (k:ℝ))).const_mul (k:ℝ)
  have hErr : Tendsto (fun n ↦ f n-a n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hRate
    filter_upwards [hq.eventually_le_const (show (0:ℝ)<1/2 by norm_num)] with n hn
    exact abs_crossoverCenterGaussianMomentLogRatio_sub_le k (d n) (hN n) hn
  have ha : Tendsto a atTop (𝓝 ((k:ℝ)*τ/2)) := by
    simpa only [sub_zero] using ((hD₂.sub hD).const_mul (k:ℝ)).div_const 2
  simpa only [sub_add_cancel,zero_add] using hErr.add ha

set_option maxHeartbeats 3000000 in
theorem ginibreDenseMoment_ratio_eq_exp_crossoverCenterGaussianMomentLogRatio
    (k s d N : ℕ) (hN : 0<N) (hSum : s+d+k=N) :
    ginibreDenseMoment s k N / ginibreDenseMoment (s+d) k N =
      Real.exp (crossoverCenterGaussianMomentLogRatio k d N) := by
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast hN
  have hCast : (s:ℝ)+(d:ℝ)+(k:ℝ)=N := by exact_mod_cast hSum
  rw [← Real.exp_log (div_pos (ginibreDenseMoment_pos _ _ hN) (ginibreDenseMoment_pos _ _ hN))]
  congr 1
  rw [← inv_div,Real.log_inv,log_ginibreDenseMoment_ratio s d k hN]
  unfold crossoverCenterGaussianMomentLogRatio
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    ∑ i ∈ Finset.range d, -Real.log (1-((k:ℝ)-(j:ℝ)+(i:ℝ))/N))]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  rw [← Finset.sum_range_reflect (fun t ↦ Real.log ((((s+t+j+1:ℕ):ℝ))/(N:ℝ))) d]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i<d := Finset.mem_range.mp hi
  have hIdx : ((s+(d-1-i)+j+1:ℕ):ℝ) + (i:ℝ) = (s:ℝ)+(d:ℝ)+(j:ℝ) := by
    exact_mod_cast (show s+(d-1-i)+j+1+i=s+d+j by omega)
  have hx : ((s+(d-1-i)+j+1:ℕ):ℝ)/(N:ℝ) =
      1-((k:ℝ)-(j:ℝ)+(i:ℝ))/(N:ℝ) := by
    apply (div_eq_iff hN₀.ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hN₀.ne']
    linarith only [hCast,hIdx]
  rw [hx]

set_option maxHeartbeats 8400000 in
theorem tendsto_crossoverCenterComplementaryGaussianMomentRatio
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let N n := W n*(l n+1)
    Tendsto (fun n ↦ ginibreDenseMoment ((W n-k)*(l n+1)) k (N n)/
      ginibreDenseMoment (N n-k) k (N n)) atTop
      (𝓝 (Real.exp (τ*(k:ℝ)^3/2))) := by
  intro N
  let d n := k*l n
  let s n := (W n-k)*(l n+1)
  let w n := (W n:ℝ)
  let M n := (N n:ℝ)
  let L n := (l n+1:ℝ)
  have hw (n : ℕ) : 0<w n := by
    change 0<(W n:ℝ)
    exact_mod_cast hW n
  have hL (n : ℕ) : 0<L n := by unfold L; positivity
  have hN (n : ℕ) : 0<N n := Nat.mul_pos (hW n) (Nat.succ_pos _)
  have hM (n : ℕ) : 0<M n := by
    change 0<(N n:ℝ)
    exact_mod_cast hN n
  have hM₀ (n : ℕ) : M n=w n*L n := by simp only [M,N,w,L,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hMAtTop : Tendsto M atTop atTop := tendsto_atTop_mono (fun n ↦ by
    rw [hM₀,mul_comm]
    exact le_mul_of_one_le_left (hw n).le (by unfold L; exact le_add_of_nonneg_left (Nat.cast_nonneg _))) hWidth
  have hLAtTop : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun n ↦ le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp hl)
  have hFrac : Tendsto (fun n ↦ (l n:ℝ)/L n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1)).sub
      (tendsto_inv_atTop_zero.comp hLAtTop)
    simp only [sub_zero,Function.comp_apply] at h
    refine h.congr fun n ↦ ?_
    change 1-(L n)⁻¹=(l n:ℝ)/L n
    have hLN := (hL n).ne'
    unfold L at hLN ⊢
    field_simp [hLN]
    ring
  have hkW : Tendsto (fun n ↦ (k:ℝ)/w n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hWidth).const_mul (k:ℝ)
  have hD : Tendsto (fun n ↦ (d n:ℝ)/M n) atTop (𝓝 0) := by
    refine (show Tendsto (fun n ↦ ((k:ℝ)/w n)*((l n:ℝ)/L n)) atTop (𝓝 0) from
      by simpa only [zero_mul] using hkW.mul hFrac).congr ?_
    intro n
    rw [hM₀]
    simp only [d,Nat.cast_mul,div_mul_div_comm]
  have hD₂ : Tendsto (fun n ↦ (d n:ℝ)^2/M n) atTop (𝓝 ((k:ℝ)^2*τ)) := by
    have h := (hRatio.const_mul ((k:ℝ)^2)).mul (hFrac.pow 2)
    simp only [one_pow,mul_one] at h
    refine h.congr fun n ↦ ?_
    rw [hM₀]
    change (k:ℝ)^2*(L n/w n)*((l n:ℝ)/L n)^2=(d n:ℝ)^2/(w n*L n)
    simp only [d,Nat.cast_mul]
    field_simp [(hw n).ne',(hL n).ne']
  have hLog := tendsto_crossoverCenterGaussianMomentLogRatio k d M hM hMAtTop hD hD₂
  rw [show (k:ℝ)*((k:ℝ)^2*τ)/2=τ*(k:ℝ)^3/2 by ring] at hLog
  have h := Real.continuous_exp.continuousAt.tendsto.comp hLog
  refine h.congr' ?_
  filter_upwards [hWidth.eventually_ge_atTop (k:ℝ)] with n hn
  have hk : k≤W n := by exact_mod_cast hn
  have hEq : s n+d n+k=N n := by
    dsimp only [s,d,N]
    rw [Nat.add_assoc,show k*l n+k=k*(l n+1) by ring,← Nat.add_mul,Nat.sub_add_cancel hk]
  have hm : s n+d n=N n-k := by omega
  change Real.exp (crossoverCenterGaussianMomentLogRatio k (d n) (N n))=
    ginibreDenseMoment (s n) k (N n)/ginibreDenseMoment (N n-k) k (N n)
  rw [← hm,ginibreDenseMoment_ratio_eq_exp_crossoverCenterGaussianMomentLogRatio k (s n) (d n) (N n) (hN n) hEq]

end NHBandPoisson
