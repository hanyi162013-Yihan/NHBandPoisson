module

public import NHBandPoisson.OpenKernelClippedLogRatioLargeCoordinates
public import NHBandPoisson.OpenPathSmoothClippedEnergyGradient

/-! The smoothly clipped log ratio has a differentiable energy part
and a Lipschitz angular prefactor. It agrees with hard clipping on
the central cube and their difference is controlled by the sparse tail. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

def openKernelSmoothClippedHomogeneousLogRatio {n : ℕ} (k : ℕ) (z : ℂ) (T : ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  openKernelClippedHomogeneousLogRatio k z (2 * T) (fun i ↦ openPathSmoothClipCoordinate T (x i))

def openKernelSmoothClippedHomogeneousAngularLogRatio {n : ℕ} (k : ℕ) (z : ℂ) (T : ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  let W : ℝ := (k + 2 : ℕ)
  let y (i : Fin (n + 1)) := openPathSmoothScaledClip W T (x i)
  openKernelHomogeneousLogPrefactor k z y -
    Real.log (kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0))

theorem openKernelSmoothClippedHomogeneousLogRatio_eq {n k : ℕ} (z : ℂ) {T : ℝ} (hT : 0 < T)
    (x : Fin (n + 1) → ℝ) :
    openKernelSmoothClippedHomogeneousLogRatio k z T x =
      openPathSmoothClippedEnergyLogRatio (‖z‖ ^ 2) (2 / 5) ((k + 2 : ℕ) : ℝ) T (WithLp.toLp 2 x) +
        openKernelSmoothClippedHomogeneousAngularLogRatio k z T x := by
  unfold openKernelSmoothClippedHomogeneousLogRatio openKernelSmoothClippedHomogeneousAngularLogRatio
  rw [openKernelClippedHomogeneousLogRatio_eq_energy_logPrefactor, openPathSmoothClippedEnergyLogRatio_eq]
  simp only [openPathClipCoordinate_eq ((abs_openPathSmoothClipCoordinate_le hT _).trans (min_le_right _ _))]
  unfold openPathCompensatedRemainder openPathSmoothScaledClip
  ring

theorem measurable_openKernelSmoothClippedHomogeneousLogRatio {n k : ℕ} (z : ℂ) (T : ℝ) :
    Measurable (openKernelSmoothClippedHomogeneousLogRatio (n := n) k z T) := by
  unfold openKernelSmoothClippedHomogeneousLogRatio
  exact (measurable_openKernelClippedHomogeneousLogRatio n k z (2 * T)).comp
    (.of_eval fun i ↦ ((contDiff_openPathSmoothClipCoordinate T).continuous.measurable.comp (measurable_pi_apply i)))

theorem exists_abs_openKernelSmoothClippedHomogeneousLogRatio_sub_hard_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ}, 100 ≤ k → ∀ z : ℂ, ‖z‖ ^ 2 ≤ 21 / 50 →
      let W : ℝ := (k + 2 : ℕ)
      let s := Real.sqrt W
      s * |‖z‖ ^ 2 - 2 / 5| ≤ B → ∀ {T : ℝ}, 1 ≤ T → 2 * T ≤ s →
      ∀ x : Fin (n + 1) → ℝ,
        |openKernelSmoothClippedHomogeneousLogRatio k z T x -
          openKernelClippedHomogeneousLogRatio k z T x| ≤
          C * (2 * T / s) * openPathLargeCoordinateSquareSum T x := by
  obtain ⟨C, hC, h⟩ := exists_abs_openKernelClippedHomogeneousLogRatio_sub_le_of_largeCoordinates hB
  refine ⟨C, hC, ?_⟩
  intro n k hk z hz W s hRad T hT hTs x
  let y (i : Fin (n + 1)) := openPathSmoothClipCoordinate T (x i)
  have hTp := zero_lt_one.trans_le hT
  have hy : y ∈ openPathIncrementCube n (2 * T) := mem_openPathIncrementCube.mpr fun i ↦
    (abs_openPathSmoothClipCoordinate_le hTp (x i)).trans (min_le_right _ _)
  have he : openKernelClippedHomogeneousLogRatio k z T y = openKernelClippedHomogeneousLogRatio k z T x := by
    simp only [openKernelClippedHomogeneousLogRatio, y, openPathClipCoordinate_smoothClip hTp]
  rw [show openKernelSmoothClippedHomogeneousLogRatio k z T x =
    openKernelClippedHomogeneousLogRatio k z (2 * T) y from rfl, ← he]
  refine (h (n := n) hk z hz hRad hT (by linarith only [hT]) hTs y hy).trans ?_
  have hW : 0 < W := by unfold W; positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  have hA : |y i| ≤ |x i| := (abs_openPathSmoothClipCoordinate_le hTp _).trans (min_le_left _ _)
  by_cases hi : T < |y i|
  · rw [ite_eq_left hi, ite_eq_left (hi.trans_le hA), ← sq_abs (y i), ← sq_abs (x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hA _
  · rw [ite_eq_right hi]
    split_ifs <;> positivity

end NHBandPoisson
