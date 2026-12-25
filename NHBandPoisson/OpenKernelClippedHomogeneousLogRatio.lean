module

public import NHBandPoisson.OpenKernelHomogeneousAngularTranslation
public import NHBandPoisson.OpenPathHomogeneousEnergyLipschitz
public import NHBandPoisson.OpenPathFlatLinearTiltedDensity

/-! Clipping the actual log ratio gives consistent bounded functions
at nested radii, with a Gaussian concentration estimate at each radius. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

def openKernelClippedHomogeneousLogRatio {n : ℕ} (k : ℕ) (z : ℂ) (T : ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  let y (i : Fin (n + 1)) := openPathClipCoordinate T (x i)
  let v := openKernelBoundaryTiltVector n ((k + 2 : ℕ) : ℝ) (‖z‖ ^ 2)
  Real.log (scaledOpenKernelHomogeneousDensity k z y) -
    Real.log (openPathFlatGaussianWeight (2 / 5) y) - v ⬝ᵥ y

theorem measurable_openKernelClippedHomogeneousLogRatio (n k : ℕ) (z : ℂ) (T : ℝ) :
    Measurable (openKernelClippedHomogeneousLogRatio (n := n) k z T) := by
  let P (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := openPathClipCoordinate T (x i)
  let v := openKernelBoundaryTiltVector n ((k + 2 : ℕ) : ℝ) (‖z‖ ^ 2)
  have hP : Measurable P := .of_eval fun i ↦ by unfold P openPathClipCoordinate; fun_prop
  have hV : Measurable (fun x ↦ v ⬝ᵥ P x) := by
    unfold dotProduct
    exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i |>.comp hP).const_mul _
  exact (((measurable_scaledOpenKernelHomogeneousDensity k z).comp hP).log.sub
    (((measurable_openPathFlatGaussianWeight (2 / 5) n).comp hP).log)).sub hV

theorem openKernelClippedHomogeneousLogRatio_eq_on_cube {n k : ℕ} (z : ℂ) {T : ℝ}
    {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n T) :
    openKernelClippedHomogeneousLogRatio k z T x =
      Real.log (scaledOpenKernelHomogeneousDensity k z x) -
        Real.log (openPathFlatLinearTiltedWeight (2 / 5)
          (openKernelBoundaryTiltVector n ((k + 2 : ℕ) : ℝ) (‖z‖ ^ 2)) x) := by
  unfold openKernelClippedHomogeneousLogRatio openPathFlatLinearTiltedWeight
  simp only [openPathClipCoordinate_eq (mem_openPathIncrementCube.mp hx _)]
  have hg : openPathFlatGaussianWeight (2 / 5) x ≠ 0 := Real.exp_ne_zero _
  rw [Real.log_mul hg (Real.exp_ne_zero _), Real.log_exp]
  ring

theorem scaledOpenKernelHomogeneousDensity_eq_exp_clippedLogRatio_mul {n k : ℕ} (z : ℂ) {T : ℝ}
    {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n T) :
    scaledOpenKernelHomogeneousDensity k z x =
      Real.exp (openKernelClippedHomogeneousLogRatio k z T x) *
        openPathFlatLinearTiltedWeight (2 / 5)
          (openKernelBoundaryTiltVector n ((k + 2 : ℕ) : ℝ) (‖z‖ ^ 2)) x := by
  rw [openKernelClippedHomogeneousLogRatio_eq_on_cube z hx, Real.exp_sub,
    Real.exp_log (scaledOpenKernelHomogeneousDensity_pos _ _ _),
    Real.exp_log (openPathFlatLinearTiltedWeight_pos _ _ _), div_mul_cancel₀ _
      (openPathFlatLinearTiltedWeight_pos _ _ _).ne']

theorem openKernelClippedHomogeneousLogRatio_eq_on_nested_cubes {n k : ℕ} (z : ℂ)
    {S T : ℝ} (hST : S ≤ T) {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n S) :
    openKernelClippedHomogeneousLogRatio k z S x = openKernelClippedHomogeneousLogRatio k z T x := by
  rw [openKernelClippedHomogeneousLogRatio_eq_on_cube z hx,
    openKernelClippedHomogeneousLogRatio_eq_on_cube z
      (mem_openPathIncrementCube.mpr fun i ↦ (mem_openPathIncrementCube.mp hx i).trans hST)]

theorem openKernelClippedHomogeneousLogRatio_zero {n : ℕ} (k : ℕ) (z : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    openKernelClippedHomogeneousLogRatio k z T (0 : Fin (n + 1) → ℝ) =
      Real.log (scaledOpenKernelHomogeneousDensity k z (0 : Fin (n + 1) → ℝ)) := by
  rw [openKernelClippedHomogeneousLogRatio_eq_on_cube z
    (mem_openPathIncrementCube.mpr fun _ ↦ by simpa only [Pi.zero_apply, abs_zero] using hT)]
  simp [openPathFlatLinearTiltedWeight, openPathFlatGaussianWeight]

private theorem log_scaledOpenKernelHomogeneousDensity_zero_bound {n k : ℕ} (hk : 100 ≤ k)
    (z : ℂ) (hz : ‖z‖ ^ 2 ≤ 21 / 50) :
    |Real.log (scaledOpenKernelHomogeneousDensity k z (0 : Fin (n + 1) → ℝ))| ≤
      765000 * |‖z‖ ^ 2 - 2 / 5| := by
  let q := ‖z‖ ^ 2
  let r : ℝ := 2 / 5
  let u := kernelTerminalAngularRate q 0
  let v := kernelTerminalAngularRate r 0
  let A := kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ)
  have h : scaledOpenKernelHomogeneousDensity k z (0 : Fin (n + 1) → ℝ) = A u / A v := by
    unfold scaledOpenKernelHomogeneousDensity openKernelHomogeneousDensity
    rw [show (fun i : Fin (n + 1) ↦ (Real.sqrt ((k + 2 : ℕ) : ℝ))⁻¹ * (0 : Fin (n + 1) → ℝ) i) = 0 by
      funext i; simp, openKernelClippedAngularRate_eq_of_abs_le_one (by norm_num : |(0 : ℝ)| ≤ 1)]
    simp [A, u, v, q, r]
  have hu : 0 ≤ u := kernelTerminalAngularRate_nonneg (sq_nonneg ‖z‖) 0
  have hv : 0 ≤ v := kernelTerminalAngularRate_nonneg (by norm_num [r]) 0
  rw [h, Real.log_div (kernelReferenceAngularAverage_pos _ _ _ hu).ne'
    (kernelReferenceAngularAverage_pos _ _ _ hv).ne']
  have h := abs_log_kernelReferenceAngularAverage_rate_sub_le hk z (0 : Fin (n + 1) → ℝ) hu hv
    (kernelTerminalAngularRate_le_clipping_of_near_twoFifths hz (by norm_num))
    (kernelTerminalAngularRate_le_clipping_of_near_twoFifths (by norm_num [r]) (by norm_num))
  exact h.trans ((mul_le_mul_of_nonneg_left (abs_kernelTerminalAngularRate_radius_sub_le q r 0)
    (by norm_num)).trans_eq (by unfold r q; ring))

theorem openKernelClippedHomogeneousLogRatio_eq_energy_logPrefactor {n k : ℕ}
    (z : ℂ) (T : ℝ) (x : Fin (n + 1) → ℝ) :
    let W : ℝ := (k + 2 : ℕ)
    let y (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * openPathClipCoordinate T (x i)
    let q := ‖z‖ ^ 2
    let r : ℝ := 2 / 5
    openKernelClippedHomogeneousLogRatio k z T x =
      -W * openPathCompensatedRemainder r r y -
        W * (openPathCompensatedEnergy q q y - openPathCompensatedEnergy r r y) +
        openKernelHomogeneousLogPrefactor k z y -
        Real.log (kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ)
          (openKernelClippedAngularRate 0)) := by
  intro W y q r
  let P (i : Fin (n + 1)) := openPathClipCoordinate T (x i)
  have hW : 0 < W := by unfold W; positivity
  change Real.log (scaledOpenKernelHomogeneousDensity k z P) -
    Real.log (openPathFlatGaussianWeight r P) - openKernelBoundaryTiltVector n W q ⬝ᵥ P = _
  rw [log_scaledOpenKernelHomogeneousDensity_eq, openPathFlatGaussianWeight, Real.log_exp]
  have hQ := width_mul_openFlatQuadraticForm_scale hW r n P
  change W * (y ⬝ᵥ (openPathFlatPrecision r n *ᵥ y)) =
    (P ⬝ᵥ (openPathFlatPrecision r n *ᵥ P)) at hQ
  rw [← hQ]
  unfold openPathCompensatedRemainder
  ring

theorem exists_openKernelClippedHomogeneousLogRatio_bounds {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ}, 100 ≤ k → ∀ z : ℂ, ‖z‖ ^ 2 ≤ 21 / 50 →
      let W : ℝ := (k + 2 : ℕ)
      let s := Real.sqrt W
      s * |‖z‖ ^ 2 - 2 / 5| ≤ B → ∀ {T : ℝ}, 1 ≤ T → T ≤ s →
      let F := openKernelClippedHomogeneousLogRatio (n := n) k z T
      (∀ x y, |F x - F y| ≤ (C * T ^ 2 / s) * ∑ i, |x i - y i|) ∧
        (∀ x, |F x| ≤ 765000 * |‖z‖ ^ 2 - 2 / 5| +
          (C * T ^ 2 / s) * ∑ i, min |x i| T) := by
  obtain ⟨C, hC, hRemainder⟩ := exists_openPathCompensatedRemainder_lipschitz
  obtain ⟨D, hD, hEnergy⟩ := exists_abs_openPathCompensatedEnergy_homogeneous_sub_lipschitz
  let K := C + D * B + 255016
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro n k hk z hz W s hRad T hT hTs F
  let q := ‖z‖ ^ 2
  let r : ℝ := 2 / 5
  let δ := |q - r|
  let P (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := openPathClipCoordinate T (x i)
  let y (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := s⁻¹ * P x i
  let H := openKernelHomogeneousLogPrefactor (n := n) k z
  let E (y : Fin (n + 1) → ℝ) := openPathCompensatedEnergy q q y - openPathCompensatedEnergy r r y
  let R := T / s
  let ℓ := (K * T ^ 2 / s)
  let M₀ := Real.log (kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0))
  have hW : 0 < W := by unfold W; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hR : R ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (zero_le_one.trans hT) hs.le, (div_le_one hs).mpr hTs⟩
  have hy (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : |y x i| ≤ R := by
    unfold y P R
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_openPathClipCoordinate (zero_le_one.trans hT), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hs.le)
  have hEq (x : Fin (n + 1) → ℝ) :
      F x = -W * openPathCompensatedRemainder r r (y x) - W * E (y x) + H (y x) - M₀ := by
    exact openKernelClippedHomogeneousLogRatio_eq_energy_logPrefactor z T x
  have hLip (x x' : Fin (n + 1) → ℝ) :
      |F x - F x'| ≤ ℓ * ∑ i, |P x i - P x' i| := by
    have hY : (∑ i, |y x i - y x' i|) = s⁻¹ * ∑ i, |P x i - P x' i| := by
      unfold y
      simp_rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs), Finset.mul_sum]
    have hRem := hRemainder r r R (by norm_num [r]) (by norm_num [r]) hR (y x) (y x') (hy x) (hy x')
    have hE := hEnergy q r hR (y x) (y x') (hy x) (hy x')
    have hH := abs_openKernelHomogeneousLogPrefactor_sub_le hk z hz (y x) (y x')
      (fun i ↦ (hy x i).trans hR.2) (fun i ↦ (hy x' i).trans hR.2)
    rw [hEq, hEq]
    rw [show (-W * openPathCompensatedRemainder r r (y x) - W * E (y x) + H (y x) - M₀) -
      (-W * openPathCompensatedRemainder r r (y x') - W * E (y x') + H (y x') - M₀) =
      -W * (openPathCompensatedRemainder r r (y x) - openPathCompensatedRemainder r r (y x')) +
      (-W * (E (y x) - E (y x'))) + (H (y x) - H (y x')) by ring]
    have hRem' : |-W * (openPathCompensatedRemainder r r (y x) - openPathCompensatedRemainder r r (y x'))| ≤
        W * (C * R ^ 2 * ∑ i, |y x i - y x' i|) := by
      rw [abs_mul, abs_neg, abs_of_pos hW]
      exact mul_le_mul_of_nonneg_left hRem hW.le
    have hE' : |-W * (E (y x) - E (y x'))| ≤ W * (D * δ * R * ∑ i, |y x i - y x' i|) := by
      rw [abs_mul, abs_neg, abs_of_pos hW]
      exact mul_le_mul_of_nonneg_left hE hW.le
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hRem' hE')) hH)).trans ?_
    rw [hY]
    have hFactor : W * (D * δ * R) = D * (s * δ) * T := by
      unfold R
      rw [← show s ^ 2 = W from Real.sq_sqrt hW.le]
      field_simp [hs.ne']
    have hFactor' : W * (C * R ^ 2) = C * T ^ 2 := by
      unfold R
      rw [← show s ^ 2 = W from Real.sq_sqrt hW.le]
      field_simp [hs.ne']
    have hCoef : W * (C * R ^ 2) + W * (D * δ * R) + 255016 ≤ K * T ^ 2 := by
      rw [hFactor, hFactor']
      have hD' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRad hD.le) (zero_le_one.trans hT)
      have hT' : T ≤ T ^ 2 := le_self_pow₀ hT (by norm_num)
      have hB' := mul_le_mul_of_nonneg_left hT' (mul_nonneg hD.le hB)
      have hK' := mul_le_mul_of_nonneg_left (one_le_pow₀ hT (n := 2)) (by norm_num : (0 : ℝ) ≤ 255016)
      unfold K
      rw [add_mul, add_mul]
      linarith only [hD', hB', hK']
    calc
      _ = (W * (C * R ^ 2) + W * (D * δ * R) + 255016) * (s⁻¹ * ∑ i, |P x i - P x' i|) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hCoef (mul_nonneg (inv_nonneg.mpr hs.le)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).trans_eq (by unfold ℓ; ring)
  refine ⟨fun x x' ↦ (hLip x x').trans (mul_le_mul_of_nonneg_left ?_ (by unfold ℓ K; positivity)), ?_⟩
  · exact Finset.sum_le_sum fun i _ ↦ abs_openPathClipCoordinate_sub_le T (x i) (x' i)
  · intro x
    have hP₀ (i : Fin (n + 1)) : P 0 i = 0 := by
      change openPathClipCoordinate T 0 = 0
      exact openPathClipCoordinate_eq (by simpa only [abs_zero] using zero_le_one.trans hT)
    have h := hLip x 0
    simp only [hP₀, sub_zero, P, abs_openPathClipCoordinate (zero_le_one.trans hT)] at h
    have h₀ : |F 0| ≤ 765000 * δ := by
      unfold F
      rw [openKernelClippedHomogeneousLogRatio_zero k z (zero_le_one.trans hT)]
      exact log_scaledOpenKernelHomogeneousDensity_zero_bound hk z hz
    calc
      _ = |(F x - F 0) + F 0| := by rw [sub_add_cancel]
      _ ≤ _ := ((abs_add_le _ _).trans (add_le_add h h₀)).trans_eq (add_comm _ _)

end NHBandPoisson
