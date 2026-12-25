module

public import NHBandPoisson.OpenKernelClippedLogRatioLargeCoordinates
public import NHBandPoisson.OpenKernelClippedLogRatioCenter
public import NHBandPoisson.OpenPathCenteredLinearWeight
public import NHBandPoisson.NormalizedPositiveDensityTestIntegrable

/-! A central Gaussian tilt and a sparse quadratic weight control all
increments between the central cutoff and a wider cube. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

private theorem mul_indicator_eq_indicator_mul {X : Type*} (U : Set X) (f g : X → ℝ) :
    (fun x ↦ f x * U.indicator g x) = U.indicator (fun x ↦ f x * g x) := by
  funext x
  by_cases hx : x ∈ U <;> simp [hx]

theorem scaledOpenKernelHomogeneousDensity_centered_sparse_shell_of_moment {n k : ℕ}
    (z : ℂ) {T V b : ℝ} (hT : 0 ≤ T) (hGap : b ≤ 1 / 36)
    (P : (Fin (n + 1) → ℝ) → ℝ) (hP : Measurable P)
    (hCharge : ∀ x ∈ openPathIncrementCube n V,
      openKernelClippedHomogeneousLogRatio k z V x ≤ openKernelClippedHomogeneousLogRatio k z T x +
        b * openPathLargeCoordinateSquareSum T x)
    (hWeight :
      let W : ℝ := (k + 2 : ℕ)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 n).map (fun x ↦ x.ofLp)
      let F := openKernelClippedHomogeneousLogRatio (n := n) k z T
      let d := openKernelClippedLogRatioCenter n k z T
      let v := openKernelBoundaryTiltVector n W (‖z‖ ^ 2)
      let ψ (x : Fin (n + 1) → ℝ) := Real.exp (F x - d + (v ⬝ᵥ x + P x))
      Integrable (fun x ↦ ψ x ^ 2) μ) :
    let W : ℝ := (k + 2 : ℕ)
    let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 n).map (fun x ↦ x.ofLp)
    let F := openKernelClippedHomogeneousLogRatio (n := n) k z T
    let m := openKernelClippedLogRatioCenter n k z T
    let v := openKernelBoundaryTiltVector n W (‖z‖ ^ 2)
    let ψ (x : Fin (n + 1) → ℝ) := Real.exp (F x - m + (v ⬝ᵥ x + P x))
    let U := openPathIncrementCube n V ∩ (openPathIncrementCube n T)ᶜ
    let c := Real.exp (-m)
    let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    (∫ x in U, c * scaledOpenKernelHomogeneousDensity k z x * Real.exp (P x)) / Z ≤
      Real.sqrt (∫ x, ψ x ^ 2 ∂μ) * Real.sqrt ((1 + 2 * Real.exp (-(T ^ 2 / 18))) ^ (n + 1) - 1) := by
  intro W μ F m v ψ U c Z
  let X := Fin (n + 1) → ℝ
  let q : ℝ := 2 / 5
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let H (x : X) := v ⬝ᵥ x + P x
  let g := openPathFlatGaussianWeight (n := n) q
  have hF : Measurable F := measurable_openKernelClippedHomogeneousLogRatio _ _ _ _
  have hH : Measurable H := (show Measurable (fun x ↦ v ⬝ᵥ x) from by unfold dotProduct; fun_prop).add hP
  have hψ : Measurable ψ := ((hF.sub_const m).add hH).exp
  have hψ₀ (x : X) : 0 ≤ ψ x := (Real.exp_pos _).le
  let Q (x : X) := Real.exp (b * openPathLargeCoordinateSquareSum T x)
  let U₀ := (openPathIncrementCube n T)ᶜ
  have hU₀ : MeasurableSet U₀ := (measurableSet_openPathIncrementCube _ _).compl
  have hU : MeasurableSet U := (measurableSet_openPathIncrementCube _ _).inter hU₀
  let Φ := U₀.indicator Q
  have hΦ : Measurable Φ := ((measurable_openPathLargeCoordinateSquareSum T).const_mul b).exp.indicator hU₀
  have hΦ₀ (x : X) : 0 ≤ Φ x := by
    by_cases hx : x ∈ U₀
    · rw [show Φ x = Q x from Set.indicator_of_mem hx _]
      exact (Real.exp_pos _).le
    · rw [show Φ x = 0 from Set.indicator_of_notMem hx _]
  have hΦEq : (fun x ↦ Φ x ^ 2) = U₀.indicator
      (fun x ↦ Real.exp ((2 * b) * openPathLargeCoordinateSquareSum T x)) := by
    funext x
    by_cases hx : x ∈ U₀
    · simp only [Φ, Set.indicator_of_mem hx, Q, pow_two, ← Real.exp_add]
      congr 1
      ring
    · simp [Φ, hx]
  have hG := integral_openPathFlatGaussianWeight_exp_largeCoordinateSquareSum_compl_le
    (n := n) hT (by linarith only [hGap] : 2 * b ≤ 1 / 9)
  have hgM := measurable_openPathFlatGaussianWeight q n
  have hgI := integrable_openPathFlatGaussianWeight hq hq' n
  have hg₀ (x : X) : 0 < g x := Real.exp_pos _
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume hgM hgI hg₀
  have hμ : μ = (normalizedPositiveDensityLaw volume g hgM hgI hg₀ : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' n hgI
  have hMulEq :
      (fun x ↦ g x * Φ x ^ 2) = U₀.indicator
        (fun x ↦ g x * Real.exp ((2 * b) * openPathLargeCoordinateSquareSum T x)) := by
    calc
      _ = (fun x ↦ g x * U₀.indicator
          (fun y ↦ Real.exp ((2 * b) * openPathLargeCoordinateSquareSum T y)) x) :=
        congrArg (fun F : X → ℝ ↦ fun x ↦ g x * F x) hΦEq
      _ = _ := mul_indicator_eq_indicator_mul _ _ _
  have hΦI : Integrable (fun x ↦ Φ x ^ 2) μ := by
    rw [hμ, integrable_normalizedPositiveDensityLaw_iff, hMulEq]
    exact (integrable_indicator_iff hU₀).mpr hG.1
  have hΦB : (∫ x, Φ x ^ 2 ∂μ) ≤ (1 + 2 * Real.exp (-(T ^ 2 / 18))) ^ (n + 1) - 1 := by
    rw [hμ, integral_normalizedPositiveDensityLaw_eq_div, hMulEq, integral_indicator hU₀]
    apply (div_le_iff₀ hZ).mpr
    refine hG.2.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
    apply sub_le_sub_right
    apply pow_le_pow_left₀ (by positivity)
    refine add_le_add le_rfl ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have h₁ : 2 * b ≤ 1 / 18 := by linarith only [hGap]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg T)
    linarith only [h₂]
  have hψLp := (memLp_two_iff_integrable_sq hψ.aestronglyMeasurable).mpr hWeight
  have hΦLp := (memLp_two_iff_integrable_sq hΦ.aestronglyMeasurable).mpr hΦI
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ hψ₀) (ae_of_all μ hΦ₀)
    (show MemLp ψ (ENNReal.ofReal 2) μ from by simpa using hψLp)
    (show MemLp Φ (ENNReal.ofReal 2) μ from by simpa using hΦLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hProdI : Integrable (fun x ↦ ψ x * Φ x) μ := hψLp.integrable_mul hΦLp
  have hDom := integrable_mul_normalizedPositiveDensityLaw volume hgM hgI hg₀ (hμ ▸ hProdI)
  let f (x : X) := c * scaledOpenKernelHomogeneousDensity k z x * Real.exp (P x)
  have hfM : Measurable f :=
    ((measurable_scaledOpenKernelHomogeneousDensity _ _).const_mul c).mul hP.exp
  have hf₀ (x : X) : 0 ≤ f x := by unfold f c; positivity [scaledOpenKernelHomogeneousDensity_pos k z x]
  have hPoint (x : X) (hx : x ∈ U) : f x ≤ g x * (ψ x * Φ x) := by
    have h' := hCharge x hx.1
    unfold f
    rw [scaledOpenKernelHomogeneousDensity_eq_exp_clippedLogRatio_mul z hx.1]
    change Real.exp (-m) * (Real.exp (openKernelClippedHomogeneousLogRatio k z V x) *
      (g x * Real.exp (v ⬝ᵥ x))) * Real.exp (P x) ≤ _
    calc
      _ ≤ Real.exp (-m) * (Real.exp (F x + b * openPathLargeCoordinateSquareSum T x) *
          (g x * Real.exp (v ⬝ᵥ x))) * Real.exp (P x) := by
        gcongr
        exact mul_nonneg (hg₀ x).le (Real.exp_pos _).le
      _ = _ := by
        rw [show Φ x = Q x from Set.indicator_of_mem hx.2 _]
        unfold Q ψ
        rw [Real.exp_add (F x), Real.exp_add (F x - m), Real.exp_add (v ⬝ᵥ x),
          Real.exp_sub, Real.exp_neg]
        ring
  have hfI : IntegrableOn f U := hDom.1.integrableOn.mono' hfM.aestronglyMeasurable
    ((ae_restrict_iff' hU).mpr (ae_of_all _ fun x hx ↦ by
      rw [Real.norm_of_nonneg (hf₀ x)]
      exact hPoint x hx))
  have hL := setIntegral_mono_on hfI hDom.1.integrableOn hU hPoint
  have hU' := setIntegral_le_integral (s := U) hDom.1
    (ae_of_all _ fun x ↦ mul_nonneg (hg₀ x).le (mul_nonneg (hψ₀ x) (hΦ₀ x)))
  have hMass : (∫ x, g x * (ψ x * Φ x)) / Z = ∫ x, ψ x * Φ x ∂μ := by
    rw [hDom.2, ← hμ, mul_comm Z, mul_div_cancel_right₀ _ hZ.ne']
  change (∫ x in U, f x) / Z ≤ _
  refine (div_le_div_of_nonneg_right (hL.trans hU') hZ.le).trans ?_
  rw [hMass]
  refine hCS.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΦB) (Real.sqrt_nonneg _)

theorem exists_scaledOpenKernelHomogeneousDensity_centered_sparse_shell_mul_exp_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ {n k : ℕ}, 100 ≤ k → ∀ z : ℂ, ‖z‖ ^ 2 ≤ 21 / 50 →
      let W : ℝ := (k + 2 : ℕ)
      let s := Real.sqrt W
      let M : ℝ := (n + 1 : ℕ)
      s * |‖z‖ ^ 2 - 2 / 5| ≤ B → ∀ {T V : ℝ}, 1 ≤ T → T ≤ V → V ≤ s →
      C * (V / s) ≤ 1 / 36 →
      ∀ P : (Fin (n + 1) → ℝ) → ℝ, Measurable P →
      let v := openKernelBoundaryTiltVector n W (‖z‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 n).map (fun x ↦ x.ofLp)
      Integrable (fun x ↦ Real.exp (4 * (v ⬝ᵥ x + P x))) μ →
      ∀ J : ℝ, (∫ x, Real.exp (4 * (v ⬝ᵥ x + P x)) ∂μ) ≤ Real.exp (4 * J) →
      let U := openPathIncrementCube n V ∩ (openPathIncrementCube n T)ᶜ
      let c := Real.exp (-openKernelClippedLogRatioCenter n k z T)
      let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      (∫ x in U, c * scaledOpenKernelHomogeneousDensity k z x * Real.exp (P x)) / Z ≤
        Real.exp (K * (M * T ^ 4 / W) + J) *
          Real.sqrt ((1 + 2 * Real.exp (-(T ^ 2 / 18))) ^ (n + 1) - 1) := by
  let q : ℝ := 2 / 5
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  obtain ⟨A, hA, hCharge⟩ := exists_abs_openKernelClippedHomogeneousLogRatio_sub_le_of_largeCoordinates hB
  obtain ⟨C, hC, hL⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
  obtain ⟨D, hD, hBound⟩ := exists_openPathFlatGaussian_centered_exp_weight_sq_le
    (q := q) (by norm_num [q]) (by norm_num [q])
  let K := 4 * (C * D) ^ 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨A, hA, K, hK, ?_⟩
  intro n k hk z hz W s M hR T V hT hTV hVs hGap P hP v μ hVI J hVM U c Z
  have hTs := hTV.trans hVs
  let X := Fin (n + 1) → ℝ
  let F := openKernelClippedHomogeneousLogRatio (n := n) k z T
  let m := openKernelClippedLogRatioCenter n k z T
  let L := C * T ^ 2 / s
  let H (x : X) := v ⬝ᵥ x + P x
  let ψ (x : X) := Real.exp (F x - m + H x)
  have hW : 0 < W := by unfold W; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hF : Measurable F := measurable_openKernelClippedHomogeneousLogRatio _ _ _ _
  have hH : Measurable H := (show Measurable (fun x ↦ v ⬝ᵥ x) from by unfold dotProduct; fun_prop).add hP
  have hL₀ : 0 ≤ L := by unfold L; positivity
  obtain ⟨hLip, hAbs⟩ := hL (n := n) hk z hz hR hT hTs
  have hAbs' (x : X) : |F x| ≤ 765000 * |‖z‖ ^ 2 - 2 / 5| + L * (M * T) := by
    refine (hAbs x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hL₀))
    calc
      _ ≤ ∑ _i : Fin (n + 1), T := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = _ := by simp [M]
  have hψ₂ := hBound F hF hAbs' hL₀ hLip H hH hVI
  let b := A * (V / s)
  have hPoint (x : X) (hx : x ∈ openPathIncrementCube n V) :
      openKernelClippedHomogeneousLogRatio k z V x ≤ F x + b * openPathLargeCoordinateSquareSum T x := by
    have h := hCharge (n := n) hk z hz hR hT hTV hVs x hx
    have h' := (le_abs_self _).trans h
    linarith only [h']
  refine (scaledOpenKernelHomogeneousDensity_centered_sparse_shell_of_moment z
    (zero_le_one.trans hT) hGap P hP hPoint hψ₂.1).trans ?_
  have hψB : Real.sqrt (∫ x, ψ x ^ 2 ∂μ) ≤ Real.exp (K * (M * T ^ 4 / W) + J) := by
    have h := Real.sqrt_le_sqrt hVM
    rw [← Real.exp_half] at h
    have hId : M * (L * D) ^ 2 = (C * D) ^ 2 * (M * T ^ 4 / W) := by
      unfold L
      rw [← show s ^ 2 = W from Real.sq_sqrt hW.le]
      field_simp [hs.ne']
    refine (Real.sqrt_le_sqrt (hψ₂.2.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le))).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_half]
    congr 1
    rw [show 8 * M * (L * D) ^ 2 = 8 * (M * (L * D) ^ 2) by ring, hId]
    unfold K
    ring
  exact mul_le_mul_of_nonneg_right hψB (Real.sqrt_nonneg _)

end NHBandPoisson
