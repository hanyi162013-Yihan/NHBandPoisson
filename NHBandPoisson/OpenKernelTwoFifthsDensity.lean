module

public import NHBandPoisson.OpenKernelAngularPrefactor
public import NHBandPoisson.OpenKernelLogIncrementLaw
public import NHBandPoisson.OpenPathCompensatedGaussianLimit

/-! The exact homogeneous-radius kernel density agrees locally with the
clipped comparison and admits a global energy envelope. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

def openKernelTwoFifthsDensityConstant (k n : ℕ) (z : ℂ) : ℝ :=
  openKernelThetaConstant z (pathKernelAnchor (k + 1) (n + 1)) 0 *
    Real.exp (-((k + 2 : ℕ) : ℝ) * openPathPotential (fun _ ↦ 2 / 5) (0 : Fin (n + 1) → ℝ)) *
    kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0)

theorem openKernelTwoFifthsDensityConstant_pos (k n : ℕ) (z : ℂ) :
    0 < openKernelTwoFifthsDensityConstant k n z := by
  unfold openKernelTwoFifthsDensityConstant
  refine mul_pos (mul_pos ?_ (Real.exp_pos _)) (kernelReferenceAngularAverage_pos _ _ _ ?_)
  · unfold openKernelThetaConstant
    positivity
  · exact le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num)

def openKernelTwoFifthsDensity {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin (n + 1) → ℝ) : ℝ :=
  Real.exp (-((k + 2 : ℕ) : ℝ) * openPathCompensatedEnergy (2 / 5) (2 / 5) y) *
    (kernelReferenceAngularAverage k z y (kernelTerminalAngularRate (2 / 5) (y (Fin.last n))) /
      kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0))

theorem openKernelTwoFifthsDensity_pos {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin (n + 1) → ℝ) :
    0 < openKernelTwoFifthsDensity k z y := by
  unfold openKernelTwoFifthsDensity
  exact mul_pos (Real.exp_pos _) (div_pos
    (kernelReferenceAngularAverage_pos _ _ _ (kernelTerminalAngularRate_nonneg (by norm_num) _))
    (kernelReferenceAngularAverage_pos _ _ _
      (le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num))))

theorem kernelActualMixtureDensity_eq_twoFifths {n : ℕ} (k : ℕ) {z : ℂ} (hz : ‖z‖ ^ 2 = 2 / 5)
    (y : Fin (n + 1) → ℝ) :
    kernelActualMixtureDensity (k + 1) (Nat.zero_lt_succ k) z y =
      ENNReal.ofReal (openKernelTwoFifthsDensityConstant k n z * openKernelTwoFifthsDensity k z y) := by
  let W : ℝ := (k + 2 : ℕ)
  let V := openPathPotential (fun _ ↦ (2 / 5 : ℝ)) y
  let V₀ := openPathPotential (fun _ ↦ (2 / 5 : ℝ)) (0 : Fin (n + 1) → ℝ)
  let B := openKernelThetaConstant z (pathKernelAnchor (k + 1) (n + 1)) 0
  let u := kernelTerminalAngularRate (2 / 5) (y (Fin.last n))
  let A₀ := kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0)
  let A := kernelReferenceAngularAverage k z y u
  let P := kernelReferencePrefactor (k + 1) (Nat.zero_lt_succ k) z y
  let F (θ : ℝ) := Real.exp (u * W * θ) * P θ
  have hW : 0 < W := by unfold W; positivity
  have hB : 0 < B := by unfold B openKernelThetaConstant; positivity
  have hA₀ : 0 < A₀ := kernelReferenceAngularAverage_pos _ _ _
    (le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num))
  have hF : Continuous F := by
    exact (show Continuous (fun θ : ℝ ↦ Real.exp (u * W * θ)) from by fun_prop).mul
      (continuous_kernelReferencePrefactor_angle (Nat.zero_lt_succ k) z y)
  have hFI := integrable_kernelTheta_boundedContinuous (k + 1) hF
  have hFP : ∀ᵐ θ ∂kernelThetaLaw (k + 1), 0 ≤ F θ := by
    filter_upwards [ae_kernelThetaLaw_bounds (k + 1)] with θ hθ
    exact mul_nonneg (Real.exp_pos _).le (kernelReferencePrefactor_pos (Nat.zero_lt_succ k) z y θ hθ.1 hθ.2).le
  have hPoint (θ : ℝ) :
      kernelActualAngleDensity (k + 1) (Nat.zero_lt_succ k) z y θ =
        ENNReal.ofReal (B * Real.exp (-W * V)) * ENNReal.ofReal (F θ) := by
    unfold kernelActualAngleDensity
    rw [alignedPathAngleFactor_eq_terminalAngularRate, hz]
    change ENNReal.ofReal (B * Real.exp (-W * V) * Real.exp (W * θ * u)) * ENNReal.ofReal (P θ) = _
    unfold F
    rw [show W * θ * u = u * W * θ by ring,
      ENNReal.ofReal_mul (mul_nonneg hB.le (Real.exp_pos _).le), mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hInt : kernelActualMixtureDensity (k + 1) (Nat.zero_lt_succ k) z y =
      ENNReal.ofReal (B * Real.exp (-W * V)) * ENNReal.ofReal A := by
    unfold kernelActualMixtureDensity
    calc
      _ = ∫⁻ θ, ENNReal.ofReal (B * Real.exp (-W * V)) * ENNReal.ofReal (F θ) ∂kernelThetaLaw (k + 1) := by
        exact lintegral_congr hPoint
      _ = _ := by
        rw [lintegral_const_mul _ hF.measurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hFI hFP]
        unfold A
        rw [kernelReferenceAngularAverage_eq_integral]
  change _ = ENNReal.ofReal ((B * Real.exp (-W * V₀) * A₀) *
    (Real.exp (-W * openPathCompensatedEnergy (2 / 5) (2 / 5) y) * (A / A₀)))
  rw [hInt, ← ENNReal.ofReal_mul (mul_nonneg hB.le (Real.exp_pos _).le),
    openPathCompensatedEnergy_twoFifths_eq]
  apply congrArg ENNReal.ofReal
  change B * Real.exp (-W * V) * A =
    (B * Real.exp (-W * V₀) * A₀) * (Real.exp (-W * (V - V₀)) * (A / A₀))
  rw [show -W * V = -W * V₀ + -W * (V - V₀) by ring, Real.exp_add]
  field_simp [hA₀.ne']

theorem measurable_openKernelTwoFifthsDensity {n : ℕ} (k : ℕ) {z : ℂ} (hz : ‖z‖ ^ 2 = 2 / 5) :
    Measurable (openKernelTwoFifthsDensity (n := n) k z) := by
  let K := openKernelTwoFifthsDensityConstant k n z
  have hK : 0 < K := openKernelTwoFifthsDensityConstant_pos k n z
  have h := (measurable_kernelActualMixtureDensity (n := n + 1) (Nat.zero_lt_succ k) z).ennreal_toReal.div_const K
  have he : (fun y : Fin (n + 1) → ℝ ↦
      (kernelActualMixtureDensity (k + 1) (Nat.zero_lt_succ k) z y).toReal / K) =
      openKernelTwoFifthsDensity k z := by
    funext y
    rw [kernelActualMixtureDensity_eq_twoFifths k hz,
      ENNReal.toReal_ofReal (mul_nonneg hK.le (openKernelTwoFifthsDensity_pos _ _ _).le)]
    change (K * openKernelTwoFifthsDensity k z y) / K = _
    rw [mul_comm K, mul_div_cancel_right₀ _ hK.ne']
  exact he ▸ h

theorem openKernelTwoFifthsDensity_eq_clipped_of_abs_le_one {n : ℕ} (k : ℕ) (z : ℂ)
    (y : Fin (n + 1) → ℝ) (hy : |y (Fin.last n)| ≤ 1) :
    openKernelTwoFifthsDensity k z y =
      Real.exp (-((k + 2 : ℕ) : ℝ) * openPathCompensatedEnergy (2 / 5) (2 / 5) y +
        (openKernelClippedLogPrefactor k z y - openKernelClippedLogPrefactor (n := n) k z 0)) := by
  let A := kernelReferenceAngularAverage k z y (openKernelClippedAngularRate (y (Fin.last n)))
  let A₀ := kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0)
  have hA : 0 < A := kernelReferenceAngularAverage_pos _ _ _
    (le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num))
  have hA₀ : 0 < A₀ := kernelReferenceAngularAverage_pos _ _ _
    (le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num))
  unfold openKernelTwoFifthsDensity
  rw [← openKernelClippedAngularRate_eq_of_abs_le_one hy, Real.exp_add]
  change _ = Real.exp _ * Real.exp (Real.log A - Real.log A₀)
  rw [Real.exp_sub, Real.exp_log hA, Real.exp_log hA₀]

theorem openKernelTwoFifthsDensity_le_half_energy {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin (n + 1) → ℝ) :
    openKernelTwoFifthsDensity k z y ≤
      Real.exp (-(((k + 2 : ℕ) : ℝ) / 2) * openPathCompensatedEnergy (2 / 5) (2 / 5) y +
        (openKernelClippedLogPrefactor k z y - openKernelClippedLogPrefactor (n := n) k z 0)) := by
  let W : ℝ := (k + 2 : ℕ)
  let E := openPathCompensatedEnergy (2 / 5) (2 / 5) y
  let u := kernelTerminalAngularRate (2 / 5) (y (Fin.last n))
  let v := openKernelClippedAngularRate (y (Fin.last n))
  let P := kernelReferencePrefactor (k + 1) (Nat.zero_lt_succ k) z y
  let A (w : ℝ) := kernelReferenceAngularAverage k z y w
  let A₀ := kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0)
  have hW : 0 < W := by unfold W; positivity
  have hN : 0 ≤ E := (openPathCompensatedEnergy_nonneg_strict
    (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) y).1
  have hE : openPathEndpointCompensatedEnergy (2 / 5) (-y (Fin.last n)) ≤ E := by
    unfold E
    rw [openPathCompensatedEnergy_eq_sum]
    exact le_add_of_nonneg_left (add_nonneg
      (openPathEndpointEnergy_sub_tangent_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) _).1
      (Finset.sum_nonneg fun _ _ ↦ (localEnergy_sub_flat_tangent_nonneg
        (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) _ _).1))
  have hRate : u ≤ v + E / 2 := by
    rcases le_total u (24 / 25 : ℝ) with h | h
    · change u ≤ min u (24 / 25) + E / 2
      rw [min_eq_left h]
      exact le_add_of_nonneg_right (div_nonneg hN (by norm_num))
    · change u ≤ min u (24 / 25) + E / 2
      rw [min_eq_right h]
      exact (kernelTerminalAngularRate_twoFifths_le_endpointEnergy _).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right hE (by norm_num)))
  have hA₀ : 0 < A₀ := kernelReferenceAngularAverage_pos _ _ _
    (le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num))
  have hAv : 0 < A v := kernelReferenceAngularAverage_pos _ _ _
    (le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num))
  have hAvg : A u ≤ Real.exp (W * E / 2) * A v := by
    let F (w θ : ℝ) := Real.exp (w * W * θ) * P θ
    have hF (w : ℝ) : Integrable (F w) (kernelThetaLaw (k + 1)) :=
      integrable_kernelTheta_boundedContinuous _
        ((show Continuous (fun θ : ℝ ↦ Real.exp (w * W * θ)) from by fun_prop).mul
          (continuous_kernelReferencePrefactor_angle (Nat.zero_lt_succ k) z y))
    unfold A
    rw [kernelReferenceAngularAverage_eq_integral, kernelReferenceAngularAverage_eq_integral, ← integral_const_mul]
    apply integral_mono_ae (hF u) ((hF v).const_mul _)
    filter_upwards [ae_kernelThetaLaw_bounds (k + 1)] with θ hθ
    have h := mul_le_mul_of_nonneg_right hRate (mul_nonneg hW.le hθ.1)
    have hWE := mul_le_mul_of_nonneg_left hθ.2 (by positivity : 0 ≤ W * E / 2)
    have hExp : Real.exp (u * W * θ) ≤ Real.exp (W * E / 2) * Real.exp (v * W * θ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [h, hWE])
    exact (mul_le_mul_of_nonneg_right hExp (kernelReferencePrefactor_pos
      (Nat.zero_lt_succ k) z y θ hθ.1 hθ.2).le).trans_eq (by ring)
  change Real.exp (-W * E) * (A u / A₀) ≤ Real.exp (-(W / 2) * E + (Real.log (A v) - Real.log A₀))
  calc
    _ ≤ Real.exp (-W * E) * (Real.exp (W * E / 2) * A v / A₀) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAvg hA₀.le) (Real.exp_pos _).le
    _ = _ := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hAv, Real.exp_log hA₀,
        show -(W / 2) * E = -W * E + W * E / 2 by ring, Real.exp_add]
      ring

end NHBandPoisson
