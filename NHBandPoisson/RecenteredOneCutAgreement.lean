module

public import NHBandPoisson.GrowingWindowDensityRatio
public import NHBandPoisson.SingleCutWindowAgreement

/-! The natural one-cut coupling preserves fixed-window counts at
recentered locations within the admissible growing observation region. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_cutPairRecenteredWindowDisagreement_zero
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (a : ℕ → ℂ) (R : ℕ → ℝ) (hR : ∀ n,0≤R n) (hA : ∀ n,‖a n‖≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ)
    {I : Type*} [Fintype I] {B : I → Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) :
    Tendsto (fun n ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      cutPairWindowDisagreement (W n) (L n) s (z n+a n/(s:ℂ)) B) atTop (𝓝 0) := by
  classical
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let s n := Real.sqrt (N n*bulkMeanDensityLimit (W n) (z n))
  let v n := z n+a n/(s n:ℂ)
  have hνz n := hν (W n) (hW n) (z n) (hz n)
  have hNr n : 0<N n := by
    change 0<((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n))
  have hs n : 0<s n := Real.sqrt_pos_of_pos (mul_pos (hNr n) (hc.trans_le (hνz n)))
  have hsN n : c*N n≤(s n)^2 := by
    unfold s
    rw [Real.sq_sqrt (mul_nonneg (hNr n).le (hc.le.trans (hνz n))),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hνz n) (hNr n).le
  have hV : ∀ᶠ n in atTop,v n∈bulk (δ/2) := by
    filter_upwards [eventually_growingWindow_bulkDensityRatio hLower hδ hδ' W L hW hL hN
      (fun n ↦ 2*R n+1) (fun n ↦ by linarith only [hR n]) hGrowth zero_lt_one] with n hn
    have ha : a n∈closedBall (0:ℂ) (2*R n+1) := by
      rw [mem_closedBall,dist_zero_right]
      linarith only [hA n,hR n]
    exact (hn (z n) (hz n) (a n) ha).1
  let w n := if v n∈bulk (δ/2) then v n else 0
  have hZero : (0:ℂ)∈bulk (δ/2) := by
    change ‖(0:ℂ)‖^2≤1-δ/2
    rw [norm_zero,zero_pow (by norm_num)]
    linarith
  have hw n : w n∈bulk (δ/2) := by by_cases h : v n∈bulk (δ/2) <;> simp [w,h,hZero]
  have h := tendsto_cutPairWindowDisagreement_zero (δ:=δ/2) (by positivity) (by linarith) hc
    W L s w hw hs hsN hW hL hN (singleCutBandwidthScale_of_poisson hN hScale) hB hBb
  refine h.congr' (hV.mono fun n hn ↦ ?_)
  change cutPairWindowDisagreement (W n) (L n) (s n) (w n) B =
    cutPairWindowDisagreement (W n) (L n) (s n) (v n) B
  simp only [w,ite_eq_left hn]

end NHBandPoisson
