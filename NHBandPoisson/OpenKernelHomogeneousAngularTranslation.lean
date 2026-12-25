module

public import NHBandPoisson.OpenKernelAngularFlatTranslation
public import NHBandPoisson.OpenKernelNearTwoFifthsLocalComparison

/-! The terminal angle has a uniform local Lipschitz bound at varying
radius. The full log prefactor retains its bulk slope of one half. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Matrix

namespace NHBandPoisson

def openKernelHomogeneousLogPrefactor {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin (n + 1) → ℝ) : ℝ :=
  Real.log (kernelReferenceAngularAverage k z y (kernelTerminalAngularRate (‖z‖ ^ 2) (y (Fin.last n))))

private theorem abs_log_kernelReferenceAngularAverage_terminal_sub_le {k n : ℕ}
    (hk : 100 ≤ k) (z : ℂ) (hz : ‖z‖ ^ 2 ≤ 21 / 50) (y : Fin (n + 1) → ℝ)
    {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |Real.log (kernelReferenceAngularAverage k z y (kernelTerminalAngularRate (‖z‖ ^ 2) u)) -
      Real.log (kernelReferenceAngularAverage k z y (kernelTerminalAngularRate (‖z‖ ^ 2) v))| ≤
      255000 * |u - v| := by
  have hq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have h := abs_log_kernelReferenceAngularAverage_rate_sub_le hk z y
    (kernelTerminalAngularRate_nonneg hq _) (kernelTerminalAngularRate_nonneg hq _)
    (kernelTerminalAngularRate_le_clipping_of_near_twoFifths hz hu)
    (kernelTerminalAngularRate_le_clipping_of_near_twoFifths hz hv)
  refine h.trans (mul_le_mul_of_nonneg_left ((abs_kernelTerminalAngularRate_sub_le hq u v).trans ?_)
    (by norm_num))
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hz])

theorem abs_openKernelHomogeneousLogPrefactor_sub_le {k n : ℕ} (hk : 100 ≤ k) (z : ℂ)
    (hz : ‖z‖ ^ 2 ≤ 21 / 50) (x y : Fin (n + 1) → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |openKernelHomogeneousLogPrefactor k z x - openKernelHomogeneousLogPrefactor k z y| ≤
      255016 * ∑ i, |x i - y i| := by
  let u := kernelTerminalAngularRate (‖z‖ ^ 2) (x (Fin.last n))
  let v := kernelTerminalAngularRate (‖z‖ ^ 2) (y (Fin.last n))
  let A (x : Fin (n + 1) → ℝ) (u : ℝ) := Real.log (kernelReferenceAngularAverage k z x u)
  have hA := abs_log_kernelReferenceAngularAverage_profile_sub_le k z x y
    (kernelTerminalAngularRate_nonneg (sq_nonneg ‖z‖) (x (Fin.last n)))
  have hB := abs_log_kernelReferenceAngularAverage_terminal_sub_le hk z hz y
    (hx (Fin.last n)) (hy (Fin.last n))
  change |A x u - A y v| ≤ _
  rw [show A x u - A y v = (A x u - A y u) + (A y u - A y v) by ring]
  have hC : |x (Fin.last n) - y (Fin.last n)| ≤ ∑ i, |x i - y i| :=
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i - y i)) (Finset.mem_univ _)
  exact ((abs_add_le _ _).trans (add_le_add hA
    (hB.trans (mul_le_mul_of_nonneg_left hC (by norm_num))))).trans_eq (by ring)

theorem openKernelHomogeneousLogPrefactor_flatTranslation (ε : ℝ) (hε : 0 < ε) :
    ∃ R > (0 : ℝ), R ≤ 1 / 2 ∧ ∃ C ≥ (0 : ℝ), ∃ W₀ : ℕ,
      ∀ k ≥ W₀, ∀ z : ℂ, ‖z‖ ^ 2 ≤ 21 / 50 →
      ∀ (n : ℕ) (y : Fin (n + 1) → ℝ), (∀ i, |y i| ≤ R) →
      ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
      |openKernelHomogeneousLogPrefactor k z (fun i ↦ y i + t) -
        openKernelHomogeneousLogPrefactor k z (fun i ↦ y i + s) -
        (((n + 1 : ℕ) : ℝ) / 2) * (t - s)| ≤
        (ε * ((n + 1 : ℕ) : ℝ) + C) * |t - s| := by
  obtain ⟨R, hR, hR₁, C, hC, W₀, hTrans⟩ :=
    kernelReferenceAngularAverage_flatTranslation (1 / 2) ε (by norm_num) (by norm_num) hε
  refine ⟨R, hR, hR₁, C + 255000, by positivity, max 100 W₀, ?_⟩
  intro k hk z hz n y hy s hs t ht
  let u := y (Fin.last n) + t
  let v := y (Fin.last n) + s
  let A (a w : ℝ) := Real.log (kernelReferenceAngularAverage k z (fun i ↦ y i + a)
    (kernelTerminalAngularRate (‖z‖ ^ 2) w))
  have hu : |u| ≤ 1 := (abs_add_le _ _).trans (by
    have h := add_le_add (hy (Fin.last n)) (abs_le.mpr ht)
    linarith only [h, hR₁])
  have hv : |v| ≤ 1 := (abs_add_le _ _).trans (by
    have h := add_le_add (hy (Fin.last n)) (abs_le.mpr hs)
    linarith only [h, hR₁])
  have hz' : ‖z‖ ^ 2 ≤ 1 - 1 / 2 := hz.trans (by norm_num)
  have hP := hTrans k ((le_max_right _ _).trans hk) z hz' n y hy _
    (kernelTerminalAngularRate_nonneg (sq_nonneg ‖z‖) u) s hs t ht
  have hA := abs_log_kernelReferenceAngularAverage_terminal_sub_le ((le_max_left _ _).trans hk)
    z hz (fun i ↦ y i + s) hu hv
  have hUV : u - v = t - s := by unfold u v; ring
  rw [hUV] at hA
  change |A t u - A s v - (((n + 1 : ℕ) : ℝ) / 2) * (t - s)| ≤ _
  rw [show A t u - A s v - (((n + 1 : ℕ) : ℝ) / 2) * (t - s) =
    (A t u - A s u - (((n + 1 : ℕ) : ℝ) / 2) * (t - s)) + (A s u - A s v) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hP hA)).trans_eq (by ring)

theorem log_scaledOpenKernelHomogeneousDensity_eq {k n : ℕ} (z : ℂ) (x : Fin (n + 1) → ℝ) :
    let W : ℝ := (k + 2 : ℕ)
    let q := ‖z‖ ^ 2
    let y (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * x i
    let F := kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0)
    Real.log (scaledOpenKernelHomogeneousDensity k z x) =
      -W * openPathCompensatedEnergy q q y + openKernelBoundaryTiltVector n W q ⬝ᵥ x +
        (openKernelHomogeneousLogPrefactor k z y - Real.log F) := by
  intro W q y F
  let s := Real.sqrt W
  let A := kernelReferenceAngularAverage k z y (kernelTerminalAngularRate q (y (Fin.last n)))
  have hA : 0 < A := kernelReferenceAngularAverage_pos _ _ _ (kernelTerminalAngularRate_nonneg (sq_nonneg _) _)
  have hF : 0 < F := kernelReferenceAngularAverage_pos _ _ _
    (le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num))
  have hW : 0 < W := by unfold W; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hTilt : -W * (((2 - 5 * q) / 12) * (y 0 - y (Fin.last n))) =
      openKernelBoundaryTiltVector n W q ⬝ᵥ x := by
    rw [openKernelBoundaryTiltVector_dotProduct, ← show s ^ 2 = W from Real.sq_sqrt hW.le]
    change -s ^ 2 * (((2 - 5 * q) / 12) * (s⁻¹ * x 0 - s⁻¹ * x (Fin.last n))) =
      ((5 * q - 2) / 12) * Real.sqrt (s ^ 2) * (x 0 - x (Fin.last n))
    rw [Real.sqrt_sq hs.le]
    field_simp [hs.ne']
    ring
  change Real.log (Real.exp (-W * (openPathPotential (fun _ ↦ q) y - openPathPotential (fun _ ↦ q) 0)) *
    (A / F)) = -W * openPathCompensatedEnergy q q y + openKernelBoundaryTiltVector n W q ⬝ᵥ x +
      (Real.log A - Real.log F)
  rw [Real.log_mul (Real.exp_ne_zero _) (div_pos hA hF).ne', Real.log_div hA.ne' hF.ne', Real.log_exp,
    openPathPotential_sub_zero_eq_compensated_add_boundary, mul_add, hTilt]

end NHBandPoisson
