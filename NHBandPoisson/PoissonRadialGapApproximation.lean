module

public import NHBandPoisson.PoissonBinWaitingLaw
public import NHBandPoisson.BinarySuccessIndexReadout

/-! Successive occupied bin indices approximate the radial-area
spacings as the mesh tends to zero. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Metric Set Function
open scoped Topology ENNReal

namespace NHBandPoisson

theorem dist_roundedExponentialCount_mul_le {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    dist ((roundedExponentialCount h x : ℝ) * h) x ≤ h := by
  have hB := (roundedExponentialCount_eq_iff hh hx (roundedExponentialCount h x)).mp rfl
  rw [Real.dist_eq, abs_le]
  constructor
  · have h := mem_Ico.mp hB
    nlinarith only [h.2]
  · have h := mem_Ico.mp hB
    linarith only [h.1, hh]

theorem roundedExponentialCount_mono {h : ℝ} (hh : 0 < h) : Monotone (roundedExponentialCount h) :=
  fun _ _ hab ↦ Nat.floor_le_floor (div_le_div_of_nonneg_right hab hh.le)

theorem roundedExponentialCount_lt_of_gap {h x y : ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (hGap : h < y - x) : roundedExponentialCount h x < roundedExponentialCount h y := by
  have hxy : x < y := by linarith only [hGap, hh]
  refine lt_of_le_of_ne (roundedExponentialCount_mono hh hxy.le) ?_
  intro he
  let m := roundedExponentialCount h x
  have hX := (roundedExponentialCount_eq_iff hh hx m).mp rfl
  have hY := (roundedExponentialCount_eq_iff hh (hx.trans hxy.le) m).mp he.symm
  have h₀ := (mem_Ico.mp hX).1
  have h₁ := (mem_Ico.mp hY).2
  nlinarith only [h₀, h₁, hGap]

def radialAreaDifferences (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then a 0 else a j - a (j - 1)

theorem continuous_radialAreaDifferences : Continuous radialAreaDifferences := by
  apply continuous_pi
  intro j
  by_cases hj : j = 0
  · simp only [radialAreaDifferences, ite_eq_left hj]
    exact continuous_apply 0
  · simp only [radialAreaDifferences, ite_eq_right hj]
    exact (continuous_apply j).sub (continuous_apply (j - 1))

namespace PlanarPoissonSample

theorem radialAreaArrival_nonneg (x : State) (j : ℕ) : 0 ≤ radialAreaArrival x j :=
  radialArea_nonneg _

theorem ae_radialAreaArrival_strictMono : ∀ᵐ x ∂law, StrictMono (radialAreaArrival x) := by
  filter_upwards [ae_radialLabel_strictMono_and_range] with x hx
  intro i j hij
  apply mul_lt_mul_of_pos_left _ Real.pi_pos
  exact (sq_lt_sq₀ (norm_nonneg (radialSpectralPoint x i))
    (norm_nonneg (radialSpectralPoint x j))).mpr (hx.1 hij)

theorem radialAreaBinOccupied_eq_true_iff {h : ℝ} (hh : 0 < h) (x : State)
    (hAtoms : atoms x = Measure.sum (fun j : ℕ ↦ Measure.dirac (radialSpectralPoint x j))) (m : ℕ) :
    radialAreaBinOccupied h x m = true ↔ ∃ j, roundedExponentialCount h (radialAreaArrival x j) = m := by
  let B := radialAreaBin h m
  let a (j : ℕ) : ℝ≥0∞ := Measure.dirac (radialSpectralPoint x j) B
  have hB : MeasurableSet B := measurableSet_radialAreaBin h m
  have hCount : (radialAreaBinCounts h x m : ℝ≥0∞) = ∑' j, a j := by
    change (borelWindowCount B x : ℝ≥0∞) = ∑' j, a j
    rw [← atoms_apply_eq_borelWindowCount hB (isBounded_radialAreaBin h m), hAtoms, Measure.sum_apply _ hB]
  have he (j : ℕ) : radialSpectralPoint x j ∈ B ↔ roundedExponentialCount h (radialAreaArrival x j) = m :=
    (roundedExponentialCount_eq_iff hh (radialAreaArrival_nonneg x j) m).symm
  have hNonzero (j : ℕ) : a j ≠ 0 ↔ radialSpectralPoint x j ∈ B := by
    by_cases hm : radialSpectralPoint x j ∈ B <;> simp [a, Measure.dirac_apply' _ hB, hm]
  rw [radialAreaBinOccupied, decide_eq_true_eq]
  constructor
  · intro h
    by_contra! hn
    have hz : ∀ j, a j = 0 := fun j ↦ not_not.mp
      (fun hA ↦ hn j ((he j).mp ((hNonzero j).mp hA)))
    simp_rw [hz, tsum_zero] at hCount
    exact (Nat.ne_of_gt h) (by exact_mod_cast hCount)
  · rintro ⟨j, hj⟩
    have hz : 0 < a j := pos_iff_ne_zero.mpr ((hNonzero j).mpr ((he j).mpr hj))
    have h : 0 < (radialAreaBinCounts h x m : ℝ≥0∞) := by
      rw [hCount]
      exact hz.trans_le (ENNReal.le_tsum j)
    exact_mod_cast h

def radialAreaGap (x : State) : ℕ → ℝ :=
  radialAreaDifferences (radialAreaArrival x)

theorem measurable_radialAreaGap (j : ℕ) : Measurable (fun x : State ↦ radialAreaGap x j) := by
  by_cases hj : j = 0
  · simp only [radialAreaGap, radialAreaDifferences, ite_eq_left hj]
    exact (measurable_pi_apply 0).comp measurable_radialAreaArrival
  · simp only [radialAreaGap, radialAreaDifferences, ite_eq_right hj]
    exact ((measurable_pi_apply j).comp measurable_radialAreaArrival).sub
      ((measurable_pi_apply (j - 1)).comp measurable_radialAreaArrival)

theorem dist_binWaitingCounts_mul_le {h : ℝ} (hh : 0 < h) (x : State)
    (hAtoms : atoms x = Measure.sum (fun j : ℕ ↦ Measure.dirac (radialSpectralPoint x j)))
    (hOrder : Monotone (radialAreaArrival x)) (k : ℕ)
    (hGap : ∀ j < k, h < radialAreaArrival x (j + 1) - radialAreaArrival x j) :
    dist ((binWaitingCounts h x k : ℝ) * h) (radialAreaGap x k) ≤ 2 * h := by
  let u := radialAreaBinOccupied h x
  let J (j : ℕ) := roundedExponentialCount h (radialAreaArrival x j)
  have hJ : Monotone J := (roundedExponentialCount_mono hh).comp hOrder
  have hOcc (m : ℕ) : u m = true ↔ ∃ j, J j = m :=
    radialAreaBinOccupied_eq_true_iff hh x hAtoms m
  have hStrict (j : ℕ) (hj : j < k) : J j < J (j + 1) :=
    roundedExponentialCount_lt_of_gap hh (radialAreaArrival_nonneg x j) (hGap j hj)
  cases k with
  | zero =>
      have he : binWaitingCounts h x 0 = J 0 := binarySuccessGaps_zero_eq_of_indices u J hJ hOcc
      rw [he, radialAreaGap, radialAreaDifferences, ite_eq_left rfl]
      exact (dist_roundedExponentialCount_mul_le hh (radialAreaArrival_nonneg x 0)).trans
        (by linarith only [hh])
  | succ k =>
      have he : binWaitingCounts h x (k + 1) = J (k + 1) - J k - 1 :=
        binarySuccessGaps_succ_eq_of_indices u J hJ hOcc k hStrict
      have hLt := hStrict k (Nat.lt_succ_self k)
      have hCast : (binWaitingCounts h x (k + 1) : ℝ) = (J (k + 1) : ℝ) - (J k : ℝ) - 1 := by
        rw [he, Nat.cast_sub (by omega), Nat.cast_sub hLt.le, Nat.cast_one]
      have hCurr := (roundedExponentialCount_eq_iff hh (radialAreaArrival_nonneg x (k + 1)) (J (k + 1))).mp rfl
      have hPrev := (roundedExponentialCount_eq_iff hh (radialAreaArrival_nonneg x k) (J k)).mp rfl
      rw [hCast, radialAreaGap, radialAreaDifferences, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, Real.dist_eq, abs_le]
      have hc := mem_Ico.mp hCurr
      have hp := mem_Ico.mp hPrev
      constructor
      · nlinarith only [hc.2, hp.1]
      · nlinarith only [hc.1, hp.2, hh]

theorem ae_tendsto_binWaitingCounts_mul (h : ℕ → ℝ) (hPos : ∀ n, 0 < h n)
    (hZero : Tendsto h atTop (𝓝 0)) :
    ∀ᵐ x ∂law, ∀ k, Tendsto (fun n ↦ (binWaitingCounts (h n) x k : ℝ) * h n) atTop
      (𝓝 (radialAreaGap x k)) := by
  filter_upwards [ae_atoms_eq_sum_radialSpectralPoint, ae_radialAreaArrival_strictMono] with x hAtoms hOrder
  intro k
  have hS : ∀ᶠ n in atTop, ∀ j : Fin k, h n < radialAreaArrival x (j.val + 1) - radialAreaArrival x j.val :=
    eventually_all.mpr fun j ↦ (tendsto_order.mp hZero).2 _
      (sub_pos.mpr (hOrder (Nat.lt_succ_self j.val)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu : Tendsto (fun n ↦ 2 * h n) atTop (𝓝 0) := by simpa only [mul_zero] using hZero.const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hu
  filter_upwards [hS] with n hn
  exact dist_binWaitingCounts_mul_le (hPos n) x hAtoms hOrder.monotone k (fun j hj ↦ hn ⟨j, hj⟩)

end PlanarPoissonSample

end NHBandPoisson
