module

public import NHBandPoisson.FiniteSegmentWinnerStability
public import Mathlib.MeasureTheory.Function.Floor

/-! Strict winning intervals are witnessed on every sufficiently
fine dyadic grid of the segment. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def dyadicRealSegmentCenter (r : ℝ) (n j : ℕ) : ℝ :=
  ((j : ℝ)/(2 : ℝ)^n)*r

theorem eventually_exists_dyadicRealSegmentCenter_dist_lt {r u ε : ℝ}
    (hr : 0 < r) (hu : u ∈ Icc 0 r) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ j ≤ 2^n, dist (dyadicRealSegmentCenter r n j) u < ε := by
  let h (n : ℕ) := r/(2 : ℝ)^n
  have hPos (n : ℕ) : 0 < h n := div_pos hr (by positivity)
  have hZero : Tendsto h atTop (𝓝 0) := by
    have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [h,inv_pow,div_eq_mul_inv,mul_zero] using hPow.const_mul r
  filter_upwards [hZero.eventually (gt_mem_nhds hε)] with n hn
  let j := ⌊u/h n⌋₊
  have hq : 0 ≤ u/h n := div_nonneg hu.1 (hPos n).le
  have hj₀ : (j : ℝ) ≤ u/h n := Nat.floor_le hq
  have hj₁ : u/h n < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hEnd : r/h n = (2 : ℝ)^n := by
    dsimp [h]
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hr.ne']
  have hJ : j ≤ 2^n := by
    have hj := hj₀.trans ((div_le_div_of_nonneg_right hu.2 (hPos n).le).trans_eq hEnd)
    exact_mod_cast hj
  have hC : dyadicRealSegmentCenter r n j = (j : ℝ)*h n := by unfold dyadicRealSegmentCenter h; ring
  have hLo : dyadicRealSegmentCenter r n j ≤ u := hC.trans_le ((le_div_iff₀ (hPos n)).mp hj₀)
  have hHi : u < dyadicRealSegmentCenter r n j+h n := by
    have h' := (div_lt_iff₀ (hPos n)).mp hj₁
    rw [add_mul,one_mul] at h'
    rwa [hC]
  refine ⟨j,hJ,?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hLo)]
  linarith only [hHi,hn]

theorem eventually_dyadicRealSegment_strictWitnesses {I : Type*} [Finite I]
    {x : I → ℂ} {r : ℝ} (hr : 0 < r)
    (hStrict : ∀ i ∈ segmentWinnerLabels x r, ∃ t ∈ Icc 0 r, strictNearestAt x i t) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ segmentWinnerLabels x r,
      ∃ j ≤ 2^n, strictNearestAt x i (dyadicRealSegmentCenter r n j) := by
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ segmentWinnerLabels x r
  · obtain ⟨u,hu,hiu⟩ := hStrict i hi
    obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp (isOpen_strictNearestAt x i) u hiu
    exact (eventually_exists_dyadicRealSegmentCenter_dist_lt hr hu hε).mono fun _ ⟨j,hj,hDist⟩ _ ↦
      ⟨j,hj,hBall (mem_ball.mpr hDist)⟩
  · exact Eventually.of_forall fun _ h ↦ (hi h).elim

end NHBandPoisson
