module

public import NHBandPoisson.PoissonPrefactorLocalCost

/-! Boundary corrections for two good cuts. Choosing their precision
before choosing the fixed window makes the quadratic flux error smaller
than the large-deviation gain for the tested row. -/

@[expose] public noncomputable section

open Filter

namespace NHBandPoisson

theorem exists_probeFixedBuffer_precision {δ ε : ℝ} (hδ : 0<δ) (hε : 0<ε) :
    ∃ s : ℝ, 0<s ∧ 48*s≤δ ∧ 1296*s^2≤δ*ε^2/64 := by
  let t := δ*ε^2/64/1296
  have ht : 0<t := by unfold t; positivity
  let s := min (δ/48) (Real.sqrt t)
  have hs : 0<s := lt_min (by positivity) (Real.sqrt_pos.mpr ht)
  refine ⟨s,hs,?_,?_⟩
  · have : s≤δ/48 := min_le_left _ _
    linarith only [this]
  · have hst : s^2≤t := (pow_le_pow_left₀ hs.le
      (min_le_right (δ/48) (Real.sqrt t)) 2).trans_eq (Real.sq_sqrt ht.le)
    unfold t at hst
    linarith only [hst]

set_option maxHeartbeats 1200000 in
theorem eventually_probeFixedBuffer_exponent {δ D ε s : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hD : 0≤D) (hε : 0<ε)
    (hs : 0<s) (hc : 1296*s^2≤δ*ε^2/64) (B : ℕ) :
    ∀ᶠ W : ℕ in atTop, ∀ q : ℝ, 0≤q → q≤1-δ →
      ∀ η : ℕ, (η:ℝ)≤2*(W:ℝ)*s → ∀ n : ℕ,
      ∀ R : Finset (Fin (n+1)), R.card≤4*B →
        growingDensityPinnedWindowComparisonExponent W q δ D R η ≤ (W:ℝ)*ε^2/32 := by
  let M : ℝ := 4*(B:ℝ)
  let c := 11+5*D+Real.log 9
  let J := M*(c+10)+(2*M+1)*Real.log (8/δ)
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),hCast.eventually_ge_atTop (2/δ),
    hCast.eventually_ge_atTop (2/s),(Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1,
    probeFixedBuffer_log_absorb J (show 0<ε^2/64 by positivity)]
    with W hW hWide hCut hLog hRatio q hq hq' η hη n R hCard
  let w : ℝ := W
  let l := Real.log w
  let a := W-kernelBalancedLevel W q-1
  have hM : 0≤M := by unfold M; positivity
  have hRows : (R.card:ℝ)≤M := by unfold M; exact_mod_cast hCard
  have hδW : 2≤δ*w := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hWide
  have hsW : 2≤w*s := (div_le_iff₀ hs).mp hCut
  have hw₂ : 2≤w := by unfold w; exact_mod_cast hW
  have hw : 0<w := by linarith
  have hc₀ : 0≤c := by unfold c; positivity
  have hcl : c≤c*l := le_mul_of_one_le_right hc₀ hLog
  have hB : 11+5*D+Real.log 9+5*Real.log (w+1)≤(c+10)*l := by
    have hL : Real.log (w+1) ≤ 2*l := by
      have h := Real.log_le_log (by positivity : 0<w+1)
        (by nlinarith only [hw₂,sq_nonneg (w-2)] : w+1≤w^2)
      simpa [Real.log_pow,l] using h
    linarith only [hcl,hL]
  have hB₀ : 0≤11+5*D+Real.log 9+5*Real.log (w+1) := by
    have h := Real.log_nonneg (show 1≤w+1 by linarith)
    linarith only [hc₀,h]
  have h1 := mul_le_mul hRows hB hB₀ hM
  have hLogδ : 0≤Real.log (8/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have h2a : 2*(R.card:ℝ)+1≤(2*M+1)*l := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hLog)
    linarith only [hRows]
  have h2 := mul_le_mul_of_nonneg_right h2a hLogδ
  have hW₀ : 0<W := by omega
  have ha₀ := kernelBalancedUnforced_ge hW₀ hq hδ hq'
  have haNat : 1≤W-kernelBalancedLevel W q := by
    exact_mod_cast (show (1:ℝ)≤((W-kernelBalancedLevel W q:ℕ):ℝ) by linarith only [hδW,ha₀])
  have ha : δ*w/2≤(a:ℝ) := by
    unfold a
    rw [Nat.cast_sub haNat,Nat.cast_one]
    linarith only [hδW,ha₀]
  have hDen : 0<δ*w/2 := by positivity
  have hη' : 2*(η:ℝ)+3≤6*w*s := by linarith only [hη,hsW]
  have h3 : 18*(2*(η:ℝ)+3)^2/(a:ℝ)≤w*ε^2/64 := by
    calc
      _ ≤ 18*(6*w*s)^2/(δ*w/2) := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hη' _) (by norm_num)) hDen ha
      _ ≤ _ := by
        apply (div_le_iff₀ hDen).mpr
        linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg w)]
  unfold growingDensityPinnedWindowComparisonExponent
  push_cast
  change (R.card:ℝ)*(11+5*D+Real.log 9+5*Real.log (w+1))+
    ((2:ℝ)*(R.card:ℝ)+1)*Real.log (8/δ)+18*(2*(η:ℝ)+3)^2/(a:ℝ) ≤ w*ε^2/32
  change (M*(c+10)+(2*M+1)*Real.log (8/δ))*l ≤ ε^2/64*w at hRatio
  linarith only [h1,h2,h3,hRatio]

end NHBandPoisson
