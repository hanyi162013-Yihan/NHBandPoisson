module

public import NHBandPoisson.PoissonDirectionRate

/-! The two exponential estimates in Appendix C.1 for a path with
one deleted row. The same exponent controls the allowed path length
and the exceptional probability for the maximum over all blocks. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

/-- Absorb the length factor in the two score bounds, first at the
modified parameter and then at the physical parameter. -/
theorem direction_open_two_rates {α c η U : ℝ}
    (hα : 0<α) (hc : 0<c) (hη : 0<η) (hU : 0<U) :
    ∃ b>0, ∀ᶠ W : ℝ in atTop, ∀ n : ℕ, (n:ℝ)≤Real.exp (b*W) →
      (n:ℝ)*(2*Real.exp (-α*W))≤c/6 ∧
      ENNReal.ofReal (4*(1+16/c)^2*Real.exp (-c*(W*U)/8))+
        n*ENNReal.ofReal (2*Real.exp (-(η*W)))≤ENNReal.ofReal (Real.exp (-b*W)) := by
  let b := min (α/2) (min (η/3) (c*U/16))
  let A := 4*(1+16/c)^2
  have hb : 0<b := by unfold b; positivity
  have hA : 0≤A := by unfold A; positivity
  have hbα : b≤α/2 := min_le_left _ _
  have hbη : b≤η/3 := (min_le_right _ _).trans (min_le_left _ _)
  have hbc : b≤c*U/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hs := (direction_exp_rate 0 hb 2).eventually_lt_const (by positivity : 0<c/6)
  have ht := (direction_exp_rate 0 hb (A+2)).eventually_lt_const zero_lt_one
  simp only [pow_zero,one_mul] at hs ht
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),hs,ht] with W hW hs ht n hn
  have hfactor (p q : ℝ) (h : b*W+p≤q) :
      (n:ℝ)*(2*Real.exp p)≤2*Real.exp q := by
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by norm_num)
  refine ⟨(hfactor _ _ (by nlinarith : b*W + -α*W ≤ -b*W)).trans hs.le,?_⟩
  rw [← ENNReal.ofReal_natCast n,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : -c*(W*U)/8 ≤ -b*W + -b*W := by nlinarith [mul_le_mul_of_nonneg_right hbc hW]
  have hf : b*W + -(η*W) ≤ -b*W + -b*W := by nlinarith
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hA)
    (hfactor _ _ hf)).trans ?_
  rw [← add_mul,Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le ht.le

theorem direction_open_marginal_exponential {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ d : ℕ, ∃ c∈Ioc (0:ℝ) 1, ∃ b>0, ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (r : Fin (n+1)),
      r.val+d≤n → (n:ℝ)≤Real.exp (b*((k:ℝ)+2)) → ∀ z∈bulk δ,
      12≤δ*((k:ℝ)+2) ∧
      growingDensityPinnedMarginalMeasure k r (‖z‖^2) (directionBad n (‖z‖^2) c)≤
        ENNReal.ofReal (Real.exp (-b*((k:ℝ)+2))) := by
  obtain ⟨d,c,α,W₀,hc,hα,_,h⟩ := exists_probeShare_branch_tail hδ hδ'
  obtain ⟨d',ε,m,hε,hm,hmargin⟩ := exists_openPath_regular_of_small_scores hδ hδ'
  obtain ⟨U,hU,η,hη,hg⟩ := direction_score_scale hε
  obtain ⟨b,hb,hbW⟩ := direction_open_two_rates hα hc hη hU
  have hat : Tendsto (fun k : ℕ ↦ (k:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  refine ⟨2*d+3+(2*d'+2),min m 1,⟨lt_min hm zero_lt_one,min_le_right _ _⟩,b,hb,?_⟩
  filter_upwards [eventually_ge_atTop 41,hat.eventually (eventually_ge_atTop W₀),
    hat.eventually (eventually_ge_atTop (12/δ)),hat.eventually hg,hat.eventually hbW]
      with k hk hw hw' hg hrate n r hd hn z hz
  obtain ⟨hsize,hr⟩ := hrate n hn
  have hq : ‖z‖^2 ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  have hwid : 12≤δ*((k:ℝ)+2) := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hw'
  have hgood : DirectionScoreMargin n (‖z‖^2) ε (min m 1) := by
    intro y hy j
    exact (min_le_left _ _).trans ((hmargin n (by omega) _ y _ hq.1 hq.2
      (fun _ ↦ hq) (fun _ _ ↦ rfl) hy).2 j)
  exact ⟨hwid,(direction_bad_marginal k (by omega) r z hδ hq hwid
    (by positivity : 0≤η*((k:ℝ)+2)) hg hgood (h r (by omega) z hq k hw hsize U)).trans hr⟩

end NHBandPoisson
