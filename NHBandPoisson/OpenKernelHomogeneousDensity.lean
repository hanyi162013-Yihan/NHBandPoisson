module

public import NHBandPoisson.OpenKernelAngularPrefactor
public import NHBandPoisson.OpenKernelLogIncrementLaw
public import NHBandPoisson.OpenPathCompensatedGaussianLimit

/-! At every spectral point the exact homogeneous kernel density is the
potential weight multiplied by the terminal angular average. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

def openKernelHomogeneousDensityConstant (k n : ℕ) (z : ℂ) : ℝ :=
  openKernelThetaConstant z (pathKernelAnchor (k + 1) (n + 1)) 0 *
    Real.exp (-((k + 2 : ℕ) : ℝ) * openPathPotential (fun _ ↦ ‖z‖ ^ 2) (0 : Fin (n + 1) → ℝ)) *
    kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0)

theorem openKernelHomogeneousDensityConstant_pos (k n : ℕ) (z : ℂ) :
    0 < openKernelHomogeneousDensityConstant k n z := by
  unfold openKernelHomogeneousDensityConstant
  refine mul_pos (mul_pos ?_ (Real.exp_pos _)) (kernelReferenceAngularAverage_pos _ _ _ ?_)
  · unfold openKernelThetaConstant
    positivity
  · exact le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num)

def openKernelHomogeneousDensity {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin (n + 1) → ℝ) : ℝ :=
  Real.exp (-((k + 2 : ℕ) : ℝ) * (openPathPotential (fun _ ↦ ‖z‖ ^ 2) y -
    openPathPotential (fun _ ↦ ‖z‖ ^ 2) (0 : Fin (n + 1) → ℝ))) *
    (kernelReferenceAngularAverage k z y (kernelTerminalAngularRate (‖z‖ ^ 2) (y (Fin.last n))) /
      kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0))

theorem openKernelHomogeneousDensity_pos {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin (n + 1) → ℝ) :
    0 < openKernelHomogeneousDensity k z y := by
  unfold openKernelHomogeneousDensity
  exact mul_pos (Real.exp_pos _) (div_pos
    (kernelReferenceAngularAverage_pos _ _ _ (kernelTerminalAngularRate_nonneg (by positivity) _))
    (kernelReferenceAngularAverage_pos _ _ _
      (le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num))))

theorem kernelActualMixtureDensity_eq_homogeneous {n : ℕ} (k : ℕ) (z : ℂ)
    (y : Fin (n + 1) → ℝ) :
    kernelActualMixtureDensity (k + 1) (Nat.zero_lt_succ k) z y =
      ENNReal.ofReal (openKernelHomogeneousDensityConstant k n z * openKernelHomogeneousDensity k z y) := by
  let W : ℝ := (k + 2 : ℕ)
  let V := openPathPotential (fun _ ↦ ‖z‖ ^ 2) y
  let V₀ := openPathPotential (fun _ ↦ ‖z‖ ^ 2) (0 : Fin (n + 1) → ℝ)
  let B := openKernelThetaConstant z (pathKernelAnchor (k + 1) (n + 1)) 0
  let u := kernelTerminalAngularRate (‖z‖ ^ 2) (y (Fin.last n))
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
    rw [alignedPathAngleFactor_eq_terminalAngularRate]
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
    (Real.exp (-W * (V - V₀)) * (A / A₀)))
  rw [hInt, ← ENNReal.ofReal_mul (mul_nonneg hB.le (Real.exp_pos _).le)]
  apply congrArg ENNReal.ofReal
  change B * Real.exp (-W * V) * A =
    (B * Real.exp (-W * V₀) * A₀) * (Real.exp (-W * (V - V₀)) * (A / A₀))
  rw [show -W * V = -W * V₀ + -W * (V - V₀) by ring, Real.exp_add]
  field_simp [hA₀.ne']

theorem measurable_openKernelHomogeneousDensity {n : ℕ} (k : ℕ) (z : ℂ) :
    Measurable (openKernelHomogeneousDensity (n := n) k z) := by
  let K := openKernelHomogeneousDensityConstant k n z
  have hK : 0 < K := openKernelHomogeneousDensityConstant_pos k n z
  have h := (measurable_kernelActualMixtureDensity (n := n + 1) (Nat.zero_lt_succ k) z).ennreal_toReal.div_const K
  have he : (fun y : Fin (n + 1) → ℝ ↦
      (kernelActualMixtureDensity (k + 1) (Nat.zero_lt_succ k) z y).toReal / K) =
      openKernelHomogeneousDensity k z := by
    funext y
    rw [kernelActualMixtureDensity_eq_homogeneous k z,
      ENNReal.toReal_ofReal (mul_nonneg hK.le (openKernelHomogeneousDensity_pos _ _ _).le)]
    change (K * openKernelHomogeneousDensity k z y) / K = _
    rw [mul_comm K, mul_div_cancel_right₀ _ hK.ne']
  exact he ▸ h

theorem openPathPotential_sub_zero_eq_compensated_add_boundary {n : ℕ}
    (q : ℝ) (y : Fin (n + 1) → ℝ) :
    openPathPotential (fun _ ↦ q) y - openPathPotential (fun _ ↦ q) (0 : Fin (n + 1) → ℝ) =
      openPathCompensatedEnergy q q y + ((2 - 5 * q) / 12) * (y 0 - y (Fin.last n)) := by
  unfold openPathCompensatedEnergy openPathFlatLineEnergy
  simp only [ite_self, one_mul, zero_mul, sub_self, mul_zero, add_zero]
  ring
  rfl

end NHBandPoisson
