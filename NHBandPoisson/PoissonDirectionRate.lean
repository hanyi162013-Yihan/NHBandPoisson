module

public import NHBandPoisson.PoissonDirectionMarginal

/-! Explicit polynomial tails for the physical margin. The share cutoff is
constant and the conditional score tail uses a deviation parameter linear
in the bandwidth. Both errors decay exponentially. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {W n : ℕ}


theorem direction_exp_rate (d : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun w : ℝ ↦ w^d*(b*Real.exp (-a*w))) atTop (𝓝 0) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ) a ha).const_mul b
  simpa only [mul_zero,Real.rpow_natCast,mul_left_comm b] using he

theorem direction_score_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ U > 0, ∃ η > 0, ∀ᶠ W : ℝ in atTop,
      20/W+Real.sqrt (44*(η*W)/W)+6*U ≤ ε := by
  refine ⟨ε/24,by positivity,(ε/4)^2/44,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (40/ε)] with W hW
  have hw := lt_of_lt_of_le (by positivity : 0 < 40/ε) hW
  have h : 20/W ≤ ε/2 := (div_le_iff₀ hw).mpr (by nlinarith [(div_le_iff₀ hε).mp hW])
  rw [show 44*((ε/4)^2/44 * W)/W = (ε/4)^2 by field_simp,
    Real.sqrt_sq (by positivity)]
  linarith

theorem direction_bad_rate {c η U : ℝ} (hc : 0 < c) (hη : 0 < η) (hU : 0 < U) :
    ∀ᶠ W : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ W^2 →
      ENNReal.ofReal (4*(1+16/c)^2*Real.exp (-c*(W*U)/8)) +
        n * ENNReal.ofReal (2*Real.exp (-(η*W))) ≤ ENNReal.ofReal (2/W^4) := by
  let B := 4*(1+16/c)^2
  have h1 := direction_exp_rate 4 (by positivity : 0 < c*U/8) B
  have h2 := direction_exp_rate 6 hη 2
  filter_upwards [eventually_gt_atTop (0:ℝ),h1.eventually_lt_const zero_lt_one,
    h2.eventually_lt_const zero_lt_one] with W hw h g
  intro n hn
  have he : -c*(W*U)/8 = -(c*U/8)*W := by ring
  rw [he,← ENNReal.ofReal_natCast n,← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (by positivity : 0 < W^4)).mpr
  have hn' := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*Real.exp (-(η*W)))
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hn') (by positivity : 0 ≤ W^4)) ?_
  rw [← neg_mul]
  change (B * Real.exp (-(c*U/8)*W) + W^2 * (2*Real.exp (-η*W))) * W^4 ≤ 2
  linarith only [h,g]

theorem direction_marginal_rate {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ d : ℕ, ∃ c ∈ Ioc (0:ℝ) 1, ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (r : Fin (n+1)),
      r.val + d ≤ n → (n:ℝ) ≤ ((k:ℝ)+2)^2 → ∀ z ∈ bulk δ,
      12 ≤ δ*((k:ℝ)+2) ∧
      growingDensityPinnedMarginalMeasure k r (‖z‖^2) (directionBad n (‖z‖^2) c) ≤
        ENNReal.ofReal (2/((k:ℝ)+2)^4) := by
  obtain ⟨d,c,α,W₀,hc,hα,_,h⟩ := exists_probeShare_branch_tail hδ hδ'
  obtain ⟨d',ε,b,hε,hb,hm⟩ := exists_openPath_regular_of_small_scores hδ hδ'
  obtain ⟨U,hU,η,hη,hg⟩ := direction_score_scale hε
  have hat : Tendsto (fun k : ℕ ↦ (k:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hs := (direction_exp_rate 2 hα 2).eventually_lt_const (by positivity : 0 < c/6)
  refine ⟨2*d+3+(2*d'+2),min b 1,⟨lt_min hb zero_lt_one,min_le_right _ _⟩,?_⟩
  filter_upwards [eventually_ge_atTop 41,hat.eventually (eventually_ge_atTop W₀),
    hat.eventually (eventually_ge_atTop (12/δ)),hat.eventually hg,hat.eventually hs,
    hat.eventually (direction_bad_rate hc hη hU)] with k hk hw hw' hg hs hr
  intro n r hd hn z hz
  let W := (k:ℝ)+2
  have hq : ‖z‖^2 ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  have hwid : 12 ≤ δ*W := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hw'
  have hsize : (n:ℝ)*(2*Real.exp (-α*W)) ≤ c/6 :=
    (mul_le_mul_of_nonneg_right hn (by positivity)).trans hs.le
  have hmargin : DirectionScoreMargin n (‖z‖^2) ε (min b 1) := by
    intro y hy j
    exact (min_le_left _ _).trans ((hm n (by omega) _ y _ hq.1 hq.2
      (fun _ ↦ hq) (fun _ _ ↦ rfl) hy).2 j)
  exact ⟨hwid,(direction_bad_marginal k (by omega) r z hδ hq hwid
    (by positivity : 0 ≤ η*W) hg hmargin (h r (by omega) z hq k hw hsize U)).trans (hr n hn)⟩

end NHBandPoisson

