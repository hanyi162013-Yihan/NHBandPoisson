module

public import NHBandPoisson.OpenKernelNearTwoFifthsLocalComparison
public import NHBandPoisson.OpenPathCubeShellSummation

/-! The angular and radial perturbations preserve the small Gaussian
shell tails when the linear boundary coefficient is bounded. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_scaledOpenKernelHomogeneousDensity_between_cubes_le :
    ∃ K > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧
      ∀ {k n : ℕ}, 100 ≤ k → ∀ (z : ℂ) {R B : ℝ},
        let W : ℝ := (k + 2 : ℕ)
        let a : ℝ := 2 * (1 - 2 / 5) / 9
        let M : ℝ := (n + 1 : ℕ)
        let q := ‖z‖ ^ 2
        q ≤ 21 / 50 → 0 < R → R ≤ ρ → 1 ≤ Real.sqrt W * R →
        2 * K * M ≤ a * W * R / 16 →
        0 ≤ B → Real.sqrt W * |q - 2 / 5| ≤ B →
        765000 * |q - 2 / 5| / (W * R ^ 2) + 4 * C * |q - 2 / 5| * M +
          2 * B / (Real.sqrt W * R) ≤ a / 16 →
        76516 ≤ (openPathCoercivityConstant (2 / 5) / 2) * Real.sqrt W →
        let e := Real.exp (-(a * W * R ^ 2 / 8))
        (∫ x in openPathIncrementCube n (Real.sqrt W * ρ) ∩ (openPathIncrementCube n (Real.sqrt W * R))ᶜ,
          scaledOpenKernelHomogeneousDensity k z x) ≤
          (2 * M * e / (1 - e)) * (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x) := by
  let r : ℝ := 2 / 5
  let a := 2 * (1 - r) / 9
  let L : ℝ := 76516
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨hr₀, hr₁.le⟩
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hr₁]
  have hL : 0 ≤ L := by norm_num [L]
  obtain ⟨A, hA, hCubic⟩ := exists_openPathCompensatedEnergy_cubic_error_sumSquares
  obtain ⟨C, hC, hPerturb⟩ := exists_abs_log_scaledOpenKernelHomogeneousDensity_sub_clipped_near_twoFifths
  let K := openPathLocalGaussianLoss r A L
  let β := (2 * A + L) / a
  let ρ := 1 / (2 * (β + 1))
  have hβ : 0 < β := by unfold β; positivity
  have hK : 0 < K := by
    change 0 < β + L / 2
    exact add_pos_of_pos_of_nonneg hβ (by positivity)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ₁ : ρ ≤ 1 := by
    unfold ρ
    exact (div_le_one (by positivity)).mpr (by linarith only [hβ])
  refine ⟨K, hK, C, hC, ρ, hρ, hρ₁, ?_⟩
  intro k n hk z R B W a' M q hq hR hRρ hRad hPad hB hBq hAbs hGap e
  let s := Real.sqrt W
  let δ := |q - r|
  let H := openKernelClippedLogPrefactor (n := n) k z
  let f := scaledOpenKernelHomogeneousDensity (n := n) k z
  let d := scaledOpenPathCompensatedDensity r r W H
  let v := openKernelBoundaryTiltVector n W q
  let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight r x
  have hW : 0 < W := by unfold W; positivity
  have hW₁ : 1 ≤ W := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hM : 0 < M := by unfold M; positivity
  have hδ : 0 ≤ δ := abs_nonneg _
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight r n)
    (integrable_openPathFlatGaussianWeight hr₀ hr₁ n) (fun _ ↦ Real.exp_pos _)
  have hL₀ (y : Fin (n + 1) → ℝ) : |H y - H 0| ≤ L * ∑ i, |y i| := by
    simpa only [H, L, Pi.zero_apply, sub_zero] using abs_openKernelClippedLogPrefactor_sub_le hk z y 0
  have hHM : Measurable H := (continuous_openKernelClippedLogPrefactor hk z).measurable
  have hDI : Integrable d := integrable_scaledOpenPathCompensatedDensity hr₀ (by norm_num [r])
    hr₀ (by norm_num [r]) hW₁ hGap hHM hL₀
  change (∫ x in openPathIncrementCube n (s * ρ) ∩ (openPathIncrementCube n (s * R))ᶜ, f x) ≤ _
  have hMain := setIntegral_between_openPathIncrementCubes_le_of_shellBounds (n := n) (a := a * W / 8) (f := f) hs hR hRρ
    (by positivity) hZ.le (integrable_scaledOpenKernelHomogeneousDensity k z)
    (fun x ↦ (scaledOpenKernelHomogeneousDensity_pos k z x).le)
  refine (hMain ?_).trans_eq ?_
  · intro S T hRS hRT hTρ hTS
    let U := openPathIncrementCube n (s * T) ∩ (openPathIncrementCube n (s * S))ᶜ
    let η := δ * (765000 + C * (M * (s * T) ^ 2)) + B * (s * T)
    have hS : 0 < S := hR.trans_le hRS
    have hT : 0 < T := hR.trans_le hRT
    have hU : MeasurableSet U := (measurableSet_openPathIncrementCube _ _).inter
      (measurableSet_openPathIncrementCube _ _).compl
    have hPrec : openPathLocalPrecisionDecrease r A L T ≤ 1 / 2 := by
      change β * T ≤ _
      refine (mul_le_mul_of_nonneg_left hTρ hβ.le).trans ?_
      unfold ρ
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hDS := setIntegral_scaledOpenPathCompensatedDensity_shell_le hr₀ hr₁ hW hL hA.le hT.le hS.le
      (hRad.trans (mul_le_mul_of_nonneg_left hRT hs.le)) hDI hL₀
      (hCubic r r T hr hr hT.le (hTρ.trans hρ₁)) hPrec
    have hPoint (x : Fin (n + 1) → ℝ) (hx : x ∈ U) : f x ≤ Real.exp η * d x := by
      have hx' : x ∈ openPathIncrementCube n s := mem_openPathIncrementCube.mpr fun i ↦
        (mem_openPathIncrementCube.mp hx.1 i).trans
          ((mul_le_mul_of_nonneg_left (hTρ.trans hρ₁) hs.le).trans_eq (mul_one _))
      have hZ₁ : (∑ i, x i ^ 2) ≤ M * (s * T) ^ 2 := by
        calc
          _ ≤ ∑ _ : Fin (n + 1), (s * T) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (x i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (mem_openPathIncrementCube.mp hx.1 i) _
          _ = _ := by simp [M, nsmul_eq_mul]
      have hΔ := (le_abs_self _).trans (hPerturb hk z hq x hx')
      have hB' := (le_abs_self (v ⬝ᵥ x)).trans
        ((abs_openKernelBoundaryTiltVector_dotProduct_le W q (s * T) hx.1).trans
          (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hBq (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans
              (show (5 / 6 : ℝ) * B ≤ B by linarith only [hB])) (by positivity)))
      have hP : δ * (765000 + C * ∑ i, x i ^ 2) ≤ δ * (765000 + C * (M * (s * T) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hZ₁ hC.le)) hδ
      have hLog : Real.log (f x) ≤ η + Real.log (d x) := by
        change Real.log (f x) - Real.log (d x) - v ⬝ᵥ x ≤ δ * (765000 + C * ∑ i, x i ^ 2) at hΔ
        change v ⬝ᵥ x ≤ B * (s * T) at hB'
        unfold η
        linarith only [hΔ, hP, hB']
      have hExp := Real.exp_le_exp.mpr hLog
      have hd₀ : 0 < d x := Real.exp_pos _
      rw [Real.exp_log (scaledOpenKernelHomogeneousDensity_pos k z x), Real.exp_add,
        Real.exp_log hd₀] at hExp
      exact hExp
    have hF := setIntegral_mono_on (integrable_scaledOpenKernelHomogeneousDensity k z).integrableOn
      (hDI.const_mul (Real.exp η)).integrableOn hU hPoint
    change (∫ x in U, f x) ≤ ∫ x in U, Real.exp η * d x at hF
    rw [integral_const_mul] at hF
    have hKT : K * M * T ≤ a * W * S ^ 2 / 16 := by
      calc
        _ ≤ (2 * K * M) * S := (mul_le_mul_of_nonneg_left hTS (by positivity)).trans_eq (by ring)
        _ ≤ (a * W * R / 16) * S := mul_le_mul_of_nonneg_right hPad hS.le
        _ ≤ (a * W * S / 16) * S := by gcongr
        _ = _ := by ring
    have hη : η ≤ a * W * S ^ 2 / 16 := by
      have hScale : 0 < s * R := mul_pos hs hR
      have hWS : 0 < W * R ^ 2 := by positivity
      have hTpow : (s * T) ^ 2 ≤ 4 * (W * S ^ 2) := by
        have ht := pow_le_pow_left₀ (mul_nonneg hs.le hT.le)
          (mul_le_mul_of_nonneg_left hTS hs.le) 2
        calc
          _ ≤ (s * (2 * S)) ^ 2 := ht
          _ = _ := by rw [mul_pow, Real.sq_sqrt hW.le]; ring
      have hConst : 765000 * δ ≤ (765000 * δ / (W * R ^ 2)) * (W * S ^ 2) := by
        calc
          _ = (765000 * δ / (W * R ^ 2)) * (W * R ^ 2) := (div_mul_cancel₀ _ hWS.ne').symm
          _ ≤ _ := by gcongr
      have hLinear : B * (s * T) ≤ (2 * B / (s * R)) * (W * S ^ 2) := by
        calc
          _ ≤ 2 * B * (s * S) := (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hTS hs.le) hB).trans_eq (by ring)
          _ = (2 * B / (s * R)) * ((s * R) * (s * S)) := by field_simp [hScale.ne']
          _ ≤ (2 * B / (s * R)) * ((s * S) ^ 2) := by
            rw [pow_two]
            gcongr
          _ = _ := by rw [mul_pow, Real.sq_sqrt hW.le]
      have hQuadratic := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hTpow hM.le) hC.le) hδ
      have hTot : η ≤ (765000 * δ / (W * R ^ 2) + 4 * C * δ * M + 2 * B / (s * R)) * (W * S ^ 2) := by
        unfold η
        linarith only [hConst, hLinear, hQuadratic]
      exact hTot.trans ((mul_le_mul_of_nonneg_right hAbs (by positivity)).trans_eq (by ring))
    calc
      (∫ x in U, f x) ≤ _ := hF
      _ ≤ Real.exp η * ((2 * M * Real.exp (K * M * T - a * W * S ^ 2 / 4)) * Z) :=
        mul_le_mul_of_nonneg_left hDS (Real.exp_pos _).le
      _ = (2 * M * Real.exp (η + (K * M * T - a * W * S ^ 2 / 4))) * Z := by
        rw [Real.exp_add η]
        ring
      _ ≤ (2 * M * Real.exp (-(a * W / 8 * S ^ 2))) * Z := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) hZ.le
        linarith only [hη, hKT, show a * W * S ^ 2 / 8 = a * W / 8 * S ^ 2 by ring]

  · have he : -(a * W / 8 * R ^ 2) = -(a * W * R ^ 2 / 8) := by ring
    rw [he]

end NHBandPoisson
