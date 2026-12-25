module

public import NHBandPoisson.OpenKernelHomogeneousNormalizedLaw
public import NHBandPoisson.OpenKernelAngularRatePerturbation
public import NHBandPoisson.OpenPathHomogeneousEnergyPerturbation
public import NHBandPoisson.OpenKernelTwoFifthsThreeFifthsNormalizer

/-! In a near-flat cube the actual density is the clipped density
times a linear boundary tilt and a small spectral-radius correction. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

def openKernelBoundaryTiltVector (n : ℕ) (W q : ℝ) : Fin (n + 1) → ℝ :=
  (((5 * q - 2) / 12) * Real.sqrt W) •
    (Pi.single 0 (1 : ℝ) - Pi.single (Fin.last n) (1 : ℝ))

theorem openKernelBoundaryTiltVector_dotProduct (n : ℕ) (W q : ℝ) (x : Fin (n + 1) → ℝ) :
    openKernelBoundaryTiltVector n W q ⬝ᵥ x =
      ((5 * q - 2) / 12) * Real.sqrt W * (x 0 - x (Fin.last n)) := by
  rw [openKernelBoundaryTiltVector, smul_dotProduct, sub_dotProduct]
  simp only [smul_eq_mul, single_dotProduct, one_mul]

theorem sum_abs_openKernelBoundaryTiltVector_le (n : ℕ) (W q : ℝ) :
    (∑ i, |openKernelBoundaryTiltVector n W q i|) ≤
      (5 / 6) * (Real.sqrt W * |q - 2 / 5|) := by
  let a := ((5 * q - 2) / 12) * Real.sqrt W
  have hS (j : Fin (n + 1)) : (∑ i, |(Pi.single j (1 : ℝ)) i|) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  let e : Fin (n + 1) → ℝ := Pi.single 0 1
  let f : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  change (∑ i, |a * (e i - f i)|) ≤ _
  simp_rw [abs_mul, ← Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ abs_sub (e i) (f i)
  rw [Finset.sum_add_distrib, show (∑ i, |e i|) = 1 from hS 0,
    show (∑ i, |f i|) = 1 from hS (Fin.last n)] at h
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
  change |a| * (1 + 1) = _
  unfold a
  rw [show (5 * q - 2) / 12 = (5 / 12) * (q - 2 / 5) by ring,
    abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12)]
  ring

theorem abs_openKernelBoundaryTiltVector_dotProduct_le {n : ℕ} (W q T : ℝ)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n T) :
    |openKernelBoundaryTiltVector n W q ⬝ᵥ x| ≤
      ((5 / 6) * (Real.sqrt W * |q - 2 / 5|)) * T := by
  have hT : 0 ≤ T := (abs_nonneg (x 0)).trans (mem_openPathIncrementCube.mp hx 0)
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (mem_openPathIncrementCube.mp hx i) (abs_nonneg (openKernelBoundaryTiltVector n W q i))
  rw [← Finset.sum_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (sum_abs_openKernelBoundaryTiltVector_le n W q) hT)

theorem exists_abs_log_scaledOpenKernelHomogeneousDensity_sub_clipped_near_twoFifths :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ}, 100 ≤ k → ∀ z : ℂ, ‖z‖ ^ 2 ≤ 21 / 50 →
      let W : ℝ := (k + 2 : ℕ)
      let q := ‖z‖ ^ 2
      let d := scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) W
        (openKernelClippedLogPrefactor (n := n) k z)
      ∀ x ∈ openPathIncrementCube n (Real.sqrt W),
        |Real.log (scaledOpenKernelHomogeneousDensity k z x) - Real.log (d x) -
          openKernelBoundaryTiltVector n W q ⬝ᵥ x| ≤
          |q - 2 / 5| * (765000 + C * ∑ i, x i ^ 2) := by
  obtain ⟨C, hC, hE⟩ := exists_abs_openPathCompensatedEnergy_homogeneous_sub_le
  refine ⟨C, hC, ?_⟩
  intro k n hk z hq W q d x hx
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
    exact (div_le_one hs).mpr (mem_openPathIncrementCube.mp hx i)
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
  have hd : Real.log (d x) = -W * E (2 / 5) + (Real.log (A v) - Real.log F) := by
    unfold d scaledOpenPathCompensatedDensity openKernelClippedLogPrefactor
    change Real.log (Real.exp (-W * E (2 / 5) +
      (Real.log (A (openKernelClippedAngularRate (y (Fin.last n)))) - Real.log F))) = _
    rw [Real.log_exp, hv']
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
  have hQ : W * (∑ i, y i ^ 2) = ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold y
    rw [mul_pow, inv_pow, hsSq]
    field_simp [hW.ne']
  rw [hL, hd, hV]
  rw [show -W * (E q + (2 - 5 * q) / 12 * (y 0 - y (Fin.last n))) +
      (Real.log (A u) - Real.log F) - (-W * E (2 / 5) + (Real.log (A v) - Real.log F)) -
      openKernelBoundaryTiltVector n W q ⬝ᵥ x =
      -W * (E q - E (2 / 5)) + (Real.log (A u) - Real.log (A v)) by
    rw [← hTilt]
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_pos hW]
  have hEnergy : W * |E q - E (2 / 5)| ≤ C * |q - 2 / 5| * (∑ i, x i ^ 2) := by
    exact (mul_le_mul_of_nonneg_left (hE q (2 / 5) y hy) hW.le).trans_eq (by
      rw [← hQ]
      ring)
  have hAngle : |Real.log (A u) - Real.log (A v)| ≤ 765000 * |q - 2 / 5| :=
    (abs_log_kernelReferenceAngularAverage_rate_sub_le hk z y hu₀ hv₀ hu hv).trans
      ((mul_le_mul_of_nonneg_left (abs_kernelTerminalAngularRate_radius_sub_le q (2 / 5) _) (by norm_num)).trans_eq
        (by ring))
  exact (add_le_add hEnergy hAngle).trans_eq (by ring)

end NHBandPoisson
