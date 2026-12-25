module

public import NHBandPoisson.PoissonDirectionRingBad

/-! The deleted share costs at most an exponentially small error on the set
of poor margins. Small shares use the unmodified tail, while large shares
use the ratio of the tilted and unmodified partition functions. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


theorem exp_rate (d b : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w : ℝ in atTop, b*Real.exp (-a*w) ≤ w^(-d) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d a ha).const_mul b
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually_lt_const
    (by simp : b*0 < 1)] with w hw he
  rw [Real.rpow_neg hw.le,← one_div,le_div_iff₀ (by positivity)]
  linarith only [he]

theorem share_bad_all {δ L : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ A : ℝ, ∀ᶠ W : ℕ in atTop,
      ∀ {n : ℕ} (r : Fin n), 2 ≤ n → (n:ℝ) ≤ (W:ℝ)^2 → ∀ q ∈ Icc 0 (1-δ),
      ∀ (μ : Measure (RingIncrements n)) [IsAddRightInvariant μ],
      ∀ H : RingIncrements n → ℝ, Measurable H →
      (∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) →
      ∀ [IsFiniteMeasure (μ.withDensity (gibbsWeight (fun _ ↦ q) W H))],
        ∀ u ∈ Ioo (0:ℝ) 1,
          let base := μ.withDensity (gibbsWeight (fun _ ↦ q) W H)
          (∫⁻ y in bad n q c, shareFactor W (tilt r q) u y ∂base) ≤
            ENNReal.ofReal ((W:ℝ)^(-A)) * base univ := by
  obtain ⟨c,hc,η,hη,he⟩ := score_bad hδ hδ' hL
  obtain ⟨d,b,t,hd,_,hb,_,hm⟩ := partition_margin hδ hδ' hL
  have hat : Tendsto (fun w : ℕ ↦ (w:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := (direction_exp_rate 2 hb 2).eventually_lt_const (by positivity : 0 < d/6)
  refine ⟨c,hc,fun A ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 2,hat.eventually he,hat.eventually hs,
    hat.eventually (eventually_ge_atTop t),hat.eventually (eventually_ge_atTop (8/d)),
    hat.eventually (exp_rate (A+2) 2 (by positivity : 0 < η/2)),
    hat.eventually (exp_rate A 1 (by positivity : 0 < d*η/24))]
    with W hW he hs ht hw hSmall hLarge
  intro n r hn hn' q hq μ hμ H hH hLip hFin u hu base
  have hWp : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hT (y : RingIncrements n) : tilt r q y ∈ Icc (0:ℝ) 3 :=
    ⟨(tilt_mem r hq.1 y).1,(tilt_mem r hq.1 y).2.trans (by linarith [hq.2])⟩
  by_cases h : u ≤ η/6
  · refine (setLIntegral_mono' (measurableSet_bad n q c)
      (fun y _ ↦ shareFactor_le hu y (hT y).2)).trans ?_
    rw [setLIntegral_const]
    have hTail := he hn q hq μ H hH hLip
    refine (mul_le_mul' le_rfl hTail).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = n*(2*Real.exp (3*u*W+ -η*W)) := by rw [Real.exp_add]; ring
      _ ≤ (W:ℝ)^2 * (2*Real.exp (-(η/2)*W)) := by
        gcongr
        nlinarith only [mul_le_mul_of_nonneg_right h hWp.le]
      _ ≤ (W:ℝ)^2 * (W:ℝ)^(-(A+2)) := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = _ := by rw [← Real.rpow_two,← Real.rpow_add hWp]; congr 1; ring
  · have hsize : (n:ℝ)*(2*Real.exp (-b*W)) ≤ d/6 :=
      (mul_le_mul_of_nonneg_right hn' (by positivity)).trans hs.le
    have hMean := hm r hn q hq W ht hsize μ H hH hLip
    have hwd : 8 ≤ d*W := by rw [mul_comm]; exact (div_le_iff₀ hd).mp hw
    refine (lintegral_mono_set (subset_univ _)).trans ?_
    rw [Measure.restrict_univ]
    refine (shareFactor_integral base hW hd hwd (measurable_tilt r q) hT hMean hu).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    rw [one_mul] at hLarge
    refine le_trans (Real.exp_le_exp.mpr ?_) hLarge
    apply mul_le_mul_of_nonneg_right _ hWp.le
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hd.le]

theorem share_bad {δ L : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) (A : ℝ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ᶠ W : ℕ in atTop,
      ∀ {n : ℕ} (r : Fin n), 2 ≤ n → (n:ℝ) ≤ (W:ℝ)^2 → ∀ q ∈ Icc 0 (1-δ),
      ∀ (μ : Measure (RingIncrements n)) [IsAddRightInvariant μ],
      ∀ H : RingIncrements n → ℝ, Measurable H →
      (∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) →
      ∀ [IsFiniteMeasure (μ.withDensity (gibbsWeight (fun _ ↦ q) W H))],
        ∀ u ∈ Ioo (0:ℝ) 1,
          let base := μ.withDensity (gibbsWeight (fun _ ↦ q) W H)
          (∫⁻ y in bad n q c, shareFactor W (tilt r q) u y ∂base) ≤
            ENNReal.ofReal ((W:ℝ)^(-A)) * base univ := by
  obtain ⟨c,hc,h⟩ := share_bad_all hδ hδ' hL
  exact ⟨c,hc,h A⟩

end NHBandPoisson.DirectionRing

