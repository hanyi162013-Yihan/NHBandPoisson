module

public import NHBandPoisson.GrowingWindowGridScale
public import NHBandPoisson.GrowingWindowMeanUpper
public import NHBandPoisson.BulkDensityUnfoldingModulus

/-! A bulk center and any point in its admissible growing unfolded
disk have asymptotically the same infinite-volume density. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

theorem width_sqrt_log_div_sqrt_size_le_bandwidthRatio
    {W N : ℕ} (hW : 1≤W) (hWN : 2*W≤N) (hLog : 1≤Real.log (N:ℝ)) :
    (W:ℝ)*Real.sqrt (Real.log (2*(W:ℝ)))/Real.sqrt (N:ℝ)≤poissonBandwidthRatio W N := by
  have hWr : (1:ℝ)≤W := by exact_mod_cast hW
  have hWNr : 2*(W:ℝ)≤N := by exact_mod_cast hWN
  have hLogs := Real.log_le_log (by positivity : 0<2*(W:ℝ)) hWNr
  unfold poissonBandwidthRatio
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (Real.sqrt_le_sqrt hLogs).trans ?_
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hLog (by norm_num)

set_option maxHeartbeats 1800000 in
theorem eventually_growingWindow_bulkDensityRatio
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (R : ℕ → ℝ) (hR : ∀ n,1≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ u∈closedBall (0:ℂ) (R n),
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      let v := z+u/(s:ℂ)
      v∈bulk (δ/2) ∧ |bulkMeanDensityLimit (W n) v/bulkMeanDensityLimit (W n) z-1|<ε := by
  obtain ⟨c,hc,hCν⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B,hB,_,_,_,hUpper,_,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨τ,hτ,hMod⟩ := bulkMeanDensityLimit_unfolding_modulus hδ hδ' hC hB hUpper
    (ε*c/2) (by positivity)
  let b := min 1 (min (δ*Real.sqrt c/8) (τ*Real.sqrt c))
  have hb : 0<b := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hN.eventually_ge_atTop 1,hLog.eventually_ge_atTop 1,(tendsto_order.mp hGrowth).2 b hb]
    with n hnN hLogN hSmall
  intro z hz u hu s v
  let N := W n*L n
  let ν := bulkMeanDensityLimit (W n) z
  let ζ := u/(s:ℂ)
  let θ := poissonObservationErrorScale (W n) N (R n)
  have hθ₁ : θ≤1 := hSmall.le.trans (min_le_left _ _)
  have hθδ : θ≤δ*Real.sqrt c/8 := hSmall.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθτ : θ≤τ*Real.sqrt c := hSmall.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hν := hCν (W n) (hW n) z hz
  have hν₀ := hc.trans_le hν
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ hν₀)
  have huR : ‖u‖≤R n := by simpa only [mem_closedBall,dist_zero_right] using hu
  have hR₀ : 0≤R n := zero_le_one.trans (hR n)
  have hRadius := unfoldedRadius_div_scale_le_observationScale hc hν (hR n) (hW n) hnN hLogN hθ₁
  have hsR : (‖u‖+0)/s≤δ/8 := by
    rw [add_zero]
    refine (div_le_div_of_nonneg_right huR hs.le).trans (hRadius.trans ?_)
    calc
      _ ≤ (δ*Real.sqrt c/8)/Real.sqrt c := div_le_div_of_nonneg_right hθδ (Real.sqrt_nonneg _)
      _ = _ := by field_simp [show Real.sqrt c≠0 by positivity]
  have hv : v∈bulk (δ/2) := unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hsR
    (mem_closedBall_self (by rw [zero_div]))
  have hWN : 2*W n≤N := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ ((by decide : (2:ℕ)≤4).trans (hL n))
  have hzNorm : ‖ζ‖=‖u‖/s := by
    unfold ζ
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have hUpperShift :
      ‖ζ‖*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))≤(R n*poissonBandwidthRatio (W n) N)/Real.sqrt c := by
    let d := Real.sqrt ((N:ℝ)*c)
    have hd : 0<d := Real.sqrt_pos_of_pos (mul_pos hN₀ hc)
    have hds : d≤s := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hν hN₀.le)
    rw [hzNorm]
    calc
      _ ≤ (R n/d)*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ))) := by
        have h := (div_le_div_of_nonneg_right huR hs.le).trans
          (div_le_div_of_nonneg_left hR₀ hd hds)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
      _ = R n*((W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))/Real.sqrt (N:ℝ))/Real.sqrt c := by
        unfold d
        rw [Real.sqrt_mul hN₀.le]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (width_sqrt_log_div_sqrt_size_le_bandwidthRatio (hW n) hWN hLogN) hR₀) (Real.sqrt_nonneg _)
  have hRpow : R n≤(1+R n)^4 := by
    have h := pow_le_pow_right₀ (show 1≤1+R n by linarith) (by decide : (1:ℕ)≤4)
    rw [pow_one] at h
    linarith
  have hRβ : R n*poissonBandwidthRatio (W n) N≤θ :=
    (mul_le_mul_of_nonneg_right hRpow (poissonBandwidthRatio_nonneg _ hnN)).trans
      (one_add_radius_pow_four_mul_poissonBandwidthRatio_le_observationScale hnN hR₀ hθ₁)
  have hShift : ‖ζ‖*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))≤τ :=
    hUpperShift.trans ((div_le_div_of_nonneg_right (hRβ.trans hθτ) (Real.sqrt_nonneg _)).trans_eq
      (mul_div_cancel_right₀ _ (show Real.sqrt c≠0 by positivity)))
  refine ⟨hv,?_⟩
  have hDiff := hMod (W n) (Nat.succ_le_iff.mp (hW n)) z hz ζ hShift
  change |bulkMeanDensityLimit (W n) (z+ζ)/ν-1|<ε
  rw [div_sub_one hν₀.ne',abs_div,abs_of_pos hν₀]
  apply (div_lt_iff₀ hν₀).mpr
  exact hDiff.trans_lt ((half_lt_self (mul_pos hε hc)).trans_le (mul_le_mul_of_nonneg_left hν hε.le))

theorem tendsto_bulkUnfoldingRatio_of_growingWindow
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (R : ℕ → ℝ) (hR : ∀ n,1≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0))
    (z a : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) (hA : ∀ n,‖a n‖≤R n) :
    let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
    let ν n := bulkMeanDensityLimit (W n) (z n)
    let s n := Real.sqrt (N n*ν n)
    let v n := z n+a n/(s n:ℂ)
    let ν' n := bulkMeanDensityLimit (W n) (v n)
    let r n := Real.sqrt (ν' n/ν n)
    Tendsto r atTop (𝓝 1) ∧ ∀ n,r n*s n=Real.sqrt (N n*ν' n) := by
  intro N ν s v ν' r
  obtain ⟨c,hc,hCν⟩ := hLower δ hδ hδ'
  have hν n : 0<ν n := hc.trans_le (hCν (W n) (hW n) (z n) (hz n))
  have hRatio : Tendsto (fun n ↦ ν' n/ν n) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_growingWindow_bulkDensityRatio hLower hδ hδ' W L hW hL hN R hR hGrowth hε]
      with n hn
    have hu : a n ∈ closedBall (0:ℂ) (R n) := by simpa only [mem_closedBall,dist_zero_right] using hA n
    rw [Real.dist_eq]
    exact (hn (z n) (hz n) (a n) hu).2
  refine ⟨?_,fun n ↦ ?_⟩
  · have h := (Real.continuous_sqrt.tendsto 1).comp hRatio
    rw [Real.sqrt_one] at h
    exact h
  · unfold r s
    rw [mul_comm,← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (hν n).le)]
    congr 1
    field_simp [(hν n).ne']
    exact mul_comm _ _

end NHBandPoisson
