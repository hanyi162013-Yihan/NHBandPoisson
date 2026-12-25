module

public import NHBandPoisson.OpenKernelNearTwoFifthsLocalComparison
public import NHBandPoisson.OpenPathSpectrallyCorrectedLogPrefactor

/-! Once the clipped prefactor includes the radius-dependent energy,
only the small change in the terminal angular average remains. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem abs_log_scaledOpenKernelHomogeneousDensity_sub_spectralCorrection_near_twoFifths
    {k n : ℕ} (hk : 100 ≤ k) (z : ℂ) (hq : ‖z‖ ^ 2 ≤ 21 / 50) {T : ℝ} (hT : 0 ≤ T)
    (hTR : T ≤ Real.sqrt ((k + 2 : ℕ) : ℝ)) {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n T) :
    let W : ℝ := (k + 2 : ℕ)
    let q := ‖z‖ ^ 2
    let H := openPathSpectrallyCorrectedLogPrefactor q (2 / 5) W (T / Real.sqrt W)
      (openKernelClippedLogPrefactor (n := n) k z)
    let d := scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) W H
    |Real.log (scaledOpenKernelHomogeneousDensity k z x) - Real.log (d x) -
      openKernelBoundaryTiltVector n W q ⬝ᵥ x| ≤ 765000 * |q - 2 / 5| := by
  intro W q H d
  let s := Real.sqrt W
  let y (i : Fin (n + 1)) := s⁻¹ * x i
  let u := kernelTerminalAngularRate q (y (Fin.last n))
  let v := kernelTerminalAngularRate (2 / 5) (y (Fin.last n))
  let A (b : ℝ) := kernelReferenceAngularAverage k z y b
  let F := kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0)
  let V (r : ℝ) := openPathPotential (fun _ ↦ r) y - openPathPotential (fun _ ↦ r) (0 : Fin (n + 1) → ℝ)
  let E (r : ℝ) := openPathCompensatedEnergy r r y
  have hW : 0 < W := by unfold W; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hsSq : s ^ 2 = W := Real.sq_sqrt hW.le
  have hy (i : Fin (n + 1)) : |y i| ≤ 1 := by
    unfold y
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul]
    exact (div_le_one hs).mpr ((mem_openPathIncrementCube.mp hx i).trans hTR)
  have hu₀ : 0 ≤ u := kernelTerminalAngularRate_nonneg (by unfold q; positivity) _
  have hv₀ : 0 ≤ v := kernelTerminalAngularRate_nonneg (by norm_num) _
  have hu : u ≤ 24 / 25 := kernelTerminalAngularRate_le_clipping_of_near_twoFifths hq (hy _)
  have hv : v ≤ 24 / 25 := kernelTerminalAngularRate_le_clipping_of_near_twoFifths (by norm_num) (hy _)
  have hv' : openKernelClippedAngularRate (y (Fin.last n)) = v :=
    openKernelClippedAngularRate_eq_of_abs_le_one (hy _)
  have hA : 0 < A u := kernelReferenceAngularAverage_pos _ _ _ hu₀
  have hB : 0 < A v := kernelReferenceAngularAverage_pos _ _ _ hv₀
  have hF : 0 < F := kernelReferenceAngularAverage_pos _ _ _
    (le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num))
  have hL : Real.log (scaledOpenKernelHomogeneousDensity k z x) =
      -W * V q + (Real.log (A u) - Real.log F) := by
    change Real.log (Real.exp (-W * V q) * (A u / F)) = _
    rw [Real.log_mul (Real.exp_ne_zero _) (div_pos hA hF).ne', Real.log_div hA.ne' hF.ne', Real.log_exp]
  have hR₀ : 0 ≤ T / s := div_nonneg hT hs.le
  have hyR (i : Fin (n + 1)) : |y i| ≤ T / s := by
    unfold y
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact (mul_le_mul_of_nonneg_left (mem_openPathIncrementCube.mp hx i) (inv_nonneg.mpr hs.le)).trans_eq (by ring)
  have hd : Real.log (d x) = -W * E q + (Real.log (A v) - Real.log F) := by
    change Real.log (Real.exp (-W * E (2 / 5) + (H y - H 0))) = _
    unfold H
    rw [Real.log_exp, openPathSpectrallyCorrectedLogPrefactor_eq_of_cube _ hyR,
      openPathSpectrallyCorrectedLogPrefactor_zero _ _ _ hR₀]
    unfold openKernelClippedLogPrefactor
    rw [hv']
    simp only [E, A, F, Pi.zero_apply]
    ring
  have hV : V q = E q + ((2 - 5 * q) / 12) * (y 0 - y (Fin.last n)) :=
    openPathPotential_sub_zero_eq_compensated_add_boundary q y
  have hTilt : -W * (((2 - 5 * q) / 12) * (y 0 - y (Fin.last n))) =
      openKernelBoundaryTiltVector n W q ⬝ᵥ x := by
    rw [openKernelBoundaryTiltVector_dotProduct, ← hsSq]
    change -s ^ 2 * (((2 - 5 * q) / 12) * (s⁻¹ * x 0 - s⁻¹ * x (Fin.last n))) =
      ((5 * q - 2) / 12) * Real.sqrt (s ^ 2) * (x 0 - x (Fin.last n))
    rw [Real.sqrt_sq hs.le]
    field_simp [hs.ne']
    ring
  rw [hL, hd, hV, ← hTilt]
  rw [show -W * (E q + (2 - 5 * q) / 12 * (y 0 - y (Fin.last n))) +
      (Real.log (A u) - Real.log F) - (-W * E q + (Real.log (A v) - Real.log F)) -
      -W * ((2 - 5 * q) / 12 * (y 0 - y (Fin.last n))) =
      Real.log (A u) - Real.log (A v) by ring]
  exact (abs_log_kernelReferenceAngularAverage_rate_sub_le hk z y hu₀ hv₀ hu hv).trans
    ((mul_le_mul_of_nonneg_left (abs_kernelTerminalAngularRate_radius_sub_le q (2 / 5) _) (by norm_num)).trans_eq
      (by ring))

end NHBandPoisson
