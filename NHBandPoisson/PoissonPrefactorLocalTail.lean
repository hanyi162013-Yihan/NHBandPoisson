module

public import NHBandPoisson.PoissonPrefactorLocalWindow
public import NHBandPoisson.PoissonPrefactorLocalBuffers

/-! A uniform fixed-tolerance row bound for Appendix B.4, Step 6. Choose
the cut tolerance first, then the size of the two outer buffers. Every
window between a successful pair of cuts has at most four buffer lengths,
independently of W and the total number of rows. -/

@[expose] public noncomputable section

open Filter Asymptotics

namespace NHBandPoisson

private theorem probeFixedBuffer_exp_small (B : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ W : ℕ in atTop, 8*Real.exp (-(W:ℝ))+
      (B:ℝ)*(B:ℝ)*(8*Real.exp (-(W:ℝ)*ε^2/32)) ≤ (W:ℝ)^((-1:ℝ)-2) := by
  let s := (-1:ℝ)-2
  let f (w : ℝ) := 8*Real.exp (-w)
  let g (w : ℝ) := (B:ℝ)*(B:ℝ)*(8*Real.exp (-w*ε^2/32))
  have hf : f =o[atTop] (fun w : ℝ ↦ w^s) := by
    simpa [f] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one s).const_mul_left 8
  have hg : g =o[atTop] (fun w : ℝ ↦ w^s) := by
    have h := (isLittleO_exp_neg_mul_rpow_atTop
      (show 0<ε^2/32 by positivity) s).const_mul_left ((B:ℝ)*(B:ℝ)*8)
    have e (w : ℝ) : -w*ε^2/32 = -(ε^2/32)*w := by ring
    simpa only [g,e,mul_assoc] using h
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hCast.eventually ((hf.add hg).bound zero_lt_one),
    hCast.eventually_gt_atTop 0] with W h hw
  have hh : |f W+g W|≤(W:ℝ)^s := by
    simpa [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hw s)] using h
  exact (le_abs_self _).trans hh

set_option maxHeartbeats 1800000 in
theorem poisson_fixed_row_tail : ProbeFixedRowTail := by
  classical
  intro δ hδ hδ' D hD ε hε hε'
  obtain ⟨s,hs,hsδ,hc⟩ := exists_probeFixedBuffer_precision hδ hε
  obtain ⟨U,hB,hCost⟩ := exists_probeFixedBuffer_scale D hD hs
  let B := growingDensityPinnedBufferLength U
  have hExp := eventually_probeFixedBuffer_exponent hδ hδ' hD hε hs hc B
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨U,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hCast.eventually_ge_atTop (16/δ),
    hCast.eventually_ge_atTop (2/s),hCast.eventually_ge_atTop (2/ε),
    hCost,hExp,probeFixedBuffer_exp_small B hε]
    with W hW hWide hCut hTol hCost hExp hSmall
  intro n _ r b κ q hq hq' y hy i hi
  let w : ℝ := W
  have hw : 0<w := Nat.cast_pos.mpr (by omega)
  have hδW : 16≤δ*w := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hWide
  have hδW' : 12≤δ*w := by linarith only [hδW]
  have hsW : 2≤w*s := (div_le_iff₀ hs).mp hCut
  have hεW : 2≤w*ε := (div_le_iff₀ hε).mp hTol
  let η := ⌈w*s+1⌉₊
  have hη : w*s+1≤(η:ℝ) := Nat.le_ceil _
  have hη₁ : (η:ℝ)≤2*w*s := by
    have h : (η:ℝ)<w*s+1+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,hsW]
  have hη₂ : 24*(η:ℝ)≤δ*w := by
    linarith only [hη₁,mul_le_mul_of_nonneg_right hsδ hw.le]
  have hηLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3 := by
    let a := W-kernelBalancedLevel W q
    let t := a/3
    have ha := kernelBalancedUnforced_ge (show 0<W by omega) hq hδ hq'
    have ht : a≤3*t+2 := by dsimp only [t]; omega
    have ht' : (a:ℝ)≤3*(t:ℝ)+2 := by exact_mod_cast ht
    exact_mod_cast (show 2*(η:ℝ)+2≤(t:ℝ) by linarith only [ha,ht',hη₂,hδW])
  obtain ⟨E,F,hEC,hFC,hE,hF,hWidth,hInside⟩ :=
    exists_probe_buffers (W:=U) i r B rfl (by unfold B; omega) hi.1.2 hi.1.1 hi.2.1
  have hi' := hInside i (Nat.sub_le _ _) (Nat.le_add_right _ _)
  have hMiss (A : Finset (Fin n)) (ha : ProbeOuterBuffer U r A) :=
    probeFixedBuffer_miss_bound hW r b κ q δ D hq hδ hq' hD hδW' y hy A ha
      (by omega) hB s (Real.exp (-w)) hs.le (by linarith only [hsδ,hδ']) hsW hCost
  let T := 8*Real.exp (-w*ε^2/32)
  have hWin (e : Fin n) (he : e∈E) (f : Fin n) (hf : f∈F) :
      ((Real.exp (2*D)*(1+3*w))^(growingDensityPinnedWindowBetween e f).card /
        growingDensityPinnedWindowNormalizerLower W κ q D (growingDensityPinnedWindowBetween e f) η) *
        (8*Real.exp (-w*ε^2/16)) ≤ T := by
    let R := growingDensityPinnedWindowBetween e f
    have hCard : R.card≤4*B :=
      (growingDensityPinnedWindowBetween_card_le e f).trans (hWidth e he f hf)
    have hA := growingDensityPinnedWindowComparison_le (show 0<W by omega)
      κ q δ D hq hδ hq' hδW R (growingDensityPinnedWindowBetween_boundaryCard_le e f) η hη₂
    have hAB := hA.trans (Real.exp_le_exp.mpr (hExp q hq hq' η hη₁ n R hCard))
    refine (mul_le_mul_of_nonneg_right hAB (by positivity)).trans_eq ?_
    unfold T
    rw [← mul_left_comm,← Real.exp_add]
    unfold w
    ring_nf
  refine (probeFixedBuffer_row_bound hW r b κ q δ D s ε hq hδ hq' hD hδW' y hy
    E F hE hF i hi' η hηLarge hη (Real.exp (-w)) hMiss hε.le hε' hεW).trans ?_
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun e he ↦
    Finset.sum_le_sum fun f hf ↦ hWin e he f hf)) ?_
  rw [show (∑ _e∈E,∑ _f∈F,T)=(B:ℝ)*(B:ℝ)*T by
    simp only [Finset.sum_const,nsmul_eq_mul,hEC,hFC,mul_assoc]]
  exact hSmall

end NHBandPoisson
