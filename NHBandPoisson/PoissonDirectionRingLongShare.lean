module

public import NHBandPoisson.PoissonDirectionRingLongRate

/-! The bad-margin integral after conditioning on the deleted share.
A small share preserves the exponential score bound. For a large share,
the derivative of the tilted partition function controls the whole integral. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

theorem long_share_bad {δ L : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
      ∀ {n : ℕ} (r : Fin n), 2 ≤ n → (n:ℝ) ≤ Real.exp (b*W) → ∀ q ∈ Icc 0 (1-δ),
      ∀ (μ : Measure (RingIncrements n)) [IsAddRightInvariant μ],
      ∀ H : RingIncrements n → ℝ, Measurable H →
      (∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) →
      ∀ [IsFiniteMeasure (μ.withDensity (gibbsWeight (fun _ ↦ q) W H))],
        ∀ u ∈ Ioo (0:ℝ) 1,
          let base := μ.withDensity (gibbsWeight (fun _ ↦ q) W H)
          (∫⁻ y in bad n q c, shareFactor W (tilt r q) u y ∂base) ≤
            ENNReal.ofReal (Real.exp (-b*W)) * base univ := by
  obtain ⟨c,hc,η,hη,he⟩ := score_bad hδ hδ' hL
  obtain ⟨d,α,t,hd,_,hα,_,hm⟩ := partition_margin hδ hδ' hL
  let a := min α (min (η/2) (d*η/24))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨b,hb,hbW⟩ := absorb_dimension ha (by norm_num : (0:ℝ)<2) zero_le_one
  have hat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := (direction_exp_rate 0 hb.1 1).eventually_lt_const (by positivity : 0 < d/6)
  simp only [pow_zero,one_mul] at hs
  refine ⟨c,hc,b,hb.1,?_⟩
  filter_upwards [eventually_ge_atTop 2,hat.eventually he,hat.eventually hs,hbW,
    hat.eventually_ge_atTop t,hat.eventually_ge_atTop (8/d)]
    with W hW he hs hRate ht hw
  intro n r hn hn' q hq μ hμ H hH hLip hFin u hu base
  have hWp : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hT (y : RingIncrements n) : tilt r q y ∈ Icc (0:ℝ) 3 :=
    ⟨(tilt_mem r hq.1 y).1,(tilt_mem r hq.1 y).2.trans (by linarith [hq.2])⟩
  have hnE (p : ℝ) (hp : p ≤ -a*W) :
      (n:ℝ)*(2*Real.exp p) ≤ Real.exp (-b*W) := by
    have hr := hRate n (by omega) hn'
    rw [Real.rpow_one,mul_comm 2, mul_assoc] at hr
    exact (mul_le_mul (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n (by omega : 0<W)))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp) (by norm_num))
      (by positivity) (by positivity)).trans hr
  by_cases h : u ≤ η/6
  · refine (setLIntegral_mono' (measurableSet_bad n q c)
      (fun y _ ↦ shareFactor_le hu y (hT y).2)).trans ?_
    rw [setLIntegral_const]
    have hTail := he hn q hq μ H hH hLip
    refine (mul_le_mul' le_rfl hTail).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    rw [show Real.exp (3*u*W)*(n*(2*Real.exp (-η*W))) =
      n*(2*Real.exp (3*u*W+ -η*W)) by rw [Real.exp_add]; ring]
    apply hnE
    have hη' : a ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_right h hWp.le,mul_le_mul_of_nonneg_right hη' hWp.le]
  · have hsize : (n:ℝ)*(2*Real.exp (-α*W)) ≤ d/6 :=
      (hnE _ (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hWp.le)).trans hs.le
    have hMean := hm r hn q hq W ht hsize μ H hH hLip
    have hwd : 8 ≤ d*W := by rw [mul_comm]; exact (div_le_iff₀ hd).mp hw
    refine (lintegral_mono_set (subset_univ _)).trans ?_
    rw [Measure.restrict_univ]
    refine (shareFactor_integral base hW hd hwd (measurable_tilt r q) hT hMean hu).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hWp.le
    have hbu : b ≤ d*η/24 := hb.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hbu,mul_le_mul_of_nonneg_left (le_of_not_ge h) hd.le]

end NHBandPoisson.DirectionRing
