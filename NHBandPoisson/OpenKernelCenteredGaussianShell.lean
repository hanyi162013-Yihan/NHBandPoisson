module

public import NHBandPoisson.OpenKernelCenteredGaussianShellExp

/-! Centering the log ratio at each cutoff replaces the shell cost
linear in its radius by the variance of the clipped log ratio. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_scaledOpenKernelHomogeneousDensity_centered_gaussian_shell_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ {n k : ℕ}, 100 ≤ k → ∀ z : ℂ, ‖z‖ ^ 2 ≤ 21 / 50 →
      let W : ℝ := (k + 2 : ℕ)
      let s := Real.sqrt W
      let M : ℝ := (n + 1 : ℕ)
      let a : ℝ := 2 * (1 - 2 / 5) / 9
      s * |‖z‖ ^ 2 - 2 / 5| ≤ B → ∀ {S T : ℝ}, 0 ≤ S → 1 ≤ T → T ≤ s →
      let U := openPathIncrementCube n T ∩ (openPathIncrementCube n S)ᶜ
      let c := Real.exp (-openKernelClippedLogRatioCenter n k z T)
      let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      (∫ x in U, c * scaledOpenKernelHomogeneousDensity k z x) / Z ≤
        2 * M * Real.exp (K * (M * T ^ 4 / W + B ^ 2) - a * S ^ 2 / 4) := by
  let q : ℝ := 2 / 5
  obtain ⟨K, hK, hShell⟩ := exists_scaledOpenKernelHomogeneousDensity_centered_gaussian_shell_mul_exp_le hB
  obtain ⟨D, hD, hTilt⟩ := exists_openPathFlatGaussian_linearExpMoment_le
    (q := q) (by norm_num [q]) (by norm_num [q])
  let K' := K + 2 * D
  refine ⟨K', by unfold K'; positivity, ?_⟩
  intro n k hk z hz W s M a hR S T hS hT hTs U c Z
  let v := openKernelBoundaryTiltVector n W (‖z‖ ^ 2)
  let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  have hv : (∑ i, |v i|) ≤ B := (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans
    ((mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans (by linarith only [hB]))
  have hI := (openPathFlatGaussian_linearExpMoment (by norm_num [q] : 0 ≤ q) (by norm_num [q]) v 4).1
  have hM : (∫ x, Real.exp (4 * (v ⬝ᵥ x)) ∂μ) ≤ Real.exp (4 * (2 * D * B ^ 2)) := by
    refine (hTilt v 4).trans (Real.exp_le_exp.mpr ?_)
    have hPow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hv 2
    calc
      _ ≤ D * B ^ 2 * (4 : ℝ) ^ 2 / 2 := by gcongr
      _ = _ := by ring
  have h := hShell (n := n) hk z hz hR hS hT hTs (fun _ ↦ 0) measurable_const
    (by simpa only [add_zero] using hI) (2 * D * B ^ 2) (by simpa only [add_zero] using hM)
  simp only [Real.exp_zero, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hx : 0 ≤ M * T ^ 4 / W := by unfold M W; positivity
  have hy : 0 ≤ B ^ 2 := sq_nonneg _
  unfold K'
  nlinarith only [mul_nonneg (by positivity : 0 ≤ 2 * D) hx, mul_nonneg hK.le hy]

end NHBandPoisson
