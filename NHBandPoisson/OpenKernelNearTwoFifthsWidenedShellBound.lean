module

public import NHBandPoisson.OpenKernelNearTwoFifthsLocalComparison
public import NHBandPoisson.OpenPathCubeShellSummation

/-! A local radius change can be absorbed into the Gaussian shell precision. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_scaledOpenKernelHomogeneousDensity_mul_exp_absSum_between_cubes_le_widened (t : ℝ) (ht : 0 ≤ t) :
    ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧
      ∀ {k n : ℕ}, 100 ≤ k → ∀ (z : ℂ) {R B : ℝ},
        let W : ℝ := (k + 2 : ℕ)
        let a : ℝ := 2 * (1 - 2 / 5) / 9
        let M : ℝ := (n + 1 : ℕ)
        let q := ‖z‖ ^ 2
        q ≤ 21 / 50 → 0 < R → R ≤ ρ → 1 ≤ Real.sqrt W * R →
        2 * K * M ≤ a * W * R / 16 →
        0 ≤ B → Real.sqrt W * |q - 2 / 5| ≤ B →
        |q - 2 / 5| ≤ R →
        765000 * |q - 2 / 5| / (W * R ^ 2) + 2 * B / (Real.sqrt W * R) ≤ a / 16 →
        let f (x : Fin (n + 1) → ℝ) := scaledOpenKernelHomogeneousDensity k z x *
          Real.exp (t * ((Real.sqrt W)⁻¹ * ∑ i, |x i|))
        Integrable f →
        let e := Real.exp (-(a * W * R ^ 2 / 8))
        (∫ x in openPathIncrementCube n (Real.sqrt W * ρ) ∩ (openPathIncrementCube n (Real.sqrt W * R))ᶜ,
          f x) ≤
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
  let β := (2 * (A + C) + L) / a
  let K := β + (L / 2 + t)
  let ρ := 1 / (2 * (β + 1))
  have hβ : 0 < β := by unfold β; positivity
  have hK : 0 < K := by
    exact add_pos_of_pos_of_nonneg hβ (by positivity)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ₁ : ρ ≤ 1 := by
    unfold ρ
    exact (div_le_one (by positivity)).mpr (by linarith only [hβ])
  refine ⟨K, hK, ρ, hρ, hρ₁, ?_⟩
  intro k n hk z R B W a' M q hq hR hRρ hRad hPad hB hBq hδR hAbs f hf e
  let s := Real.sqrt W
  let δ := |q - r|
  let H := openKernelClippedLogPrefactor (n := n) k z
  let f₀ := scaledOpenKernelHomogeneousDensity (n := n) k z
  let d := scaledOpenPathCompensatedDensity r r W H
  let v := openKernelBoundaryTiltVector n W q
  let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight r x
  have hW : 0 < W := by unfold W; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hδ : 0 ≤ δ := abs_nonneg _
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight r n)
    (integrable_openPathFlatGaussianWeight hr₀ hr₁ n) (fun _ ↦ Real.exp_pos _)
  have hL₀ (y : Fin (n + 1) → ℝ) : |H y - H 0| ≤ L * ∑ i, |y i| := by
    simpa only [H, L, Pi.zero_apply, sub_zero] using abs_openKernelClippedLogPrefactor_sub_le hk z y 0
  change (∫ x in openPathIncrementCube n (s * ρ) ∩ (openPathIncrementCube n (s * R))ᶜ, f x) ≤ _
  have hf₀ (x : Fin (n + 1) → ℝ) : 0 ≤ f x :=
    mul_nonneg (scaledOpenKernelHomogeneousDensity_pos k z x).le (Real.exp_pos _).le
  have hMain := setIntegral_between_openPathIncrementCubes_le_of_shellBounds (n := n) (a := a * W / 8) (f := f) hs hR hRρ
    (by positivity) hZ.le hf hf₀
  refine (hMain ?_).trans_eq ?_
  · intro S T hRS hRT hTρ hTS
    let U := openPathIncrementCube n (s * T) ∩ (openPathIncrementCube n (s * S))ᶜ
    let η := 765000 * δ + B * (s * T)
    let b₀ := openPathLocalPrecisionDecrease r A L T
    let b := β * T
    let D₀ := (L / 2) * M * T
    let D := (L / 2 + t) * M * T
    let g := openPathFlatGaussianWeight (n := n) r
    let E := openPathWidenedGaussianWeight (n := n) r b
    have hS : 0 < S := hR.trans_le hRS
    have hT : 0 < T := hR.trans_le hRT
    have hU : MeasurableSet U := (measurableSet_openPathIncrementCube _ _).inter
      (measurableSet_openPathIncrementCube _ _).compl
    have hb₀ : 0 ≤ b₀ := by unfold b₀ openPathLocalPrecisionDecrease; positivity
    have hb : 0 ≤ b := mul_nonneg hβ.le hT.le
    have hb' : b ≤ 1 / 2 := by
      change β * T ≤ _
      refine (mul_le_mul_of_nonneg_left hTρ hβ.le).trans ?_
      unfold ρ
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hbb : b₀ ≤ b := by
      unfold b b₀ β openPathLocalPrecisionDecrease
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ ha.le) hT.le
      linarith only [hC]
    have hb₀₁ : b₀ ≤ 1 := hbb.trans (hb'.trans (by norm_num))
    have hPoint₀ (x : Fin (n + 1) → ℝ) (hx : x ∈ U) : f₀ x ≤ Real.exp (η + D₀) * E x := by
      have hx' : x ∈ openPathIncrementCube n s := mem_openPathIncrementCube.mpr fun i ↦
        (mem_openPathIncrementCube.mp hx.1 i).trans
          ((mul_le_mul_of_nonneg_left (hTρ.trans hρ₁) hs.le).trans_eq (mul_one _))
      have hΔ := (le_abs_self _).trans (hPerturb hk z hq x hx')
      have hB' := (le_abs_self (v ⬝ᵥ x)).trans
        ((abs_openKernelBoundaryTiltVector_dotProduct_le W q (s * T) hx.1).trans
          (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hBq (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans
              (show (5 / 6 : ℝ) * B ≤ B by linarith only [hB])) (by positivity)))
      let X := ∑ i, x i ^ 2
      have hLog : Real.log (f₀ x) ≤ η + (C * δ) * X + Real.log (d x) := by
        change Real.log (f₀ x) - Real.log (d x) - v ⬝ᵥ x ≤ δ * (765000 + C * X) at hΔ
        change v ⬝ᵥ x ≤ B * (s * T) at hB'
        unfold η
        linarith only [hΔ, hB', show δ * (765000 + C * X) = 765000 * δ + (C * δ) * X by ring]
      have hExp := Real.exp_le_exp.mpr hLog
      have hd₀ : 0 < d x := Real.exp_pos _
      rw [Real.exp_log (scaledOpenKernelHomogeneousDensity_pos k z x), Real.exp_add (η + C * δ * X),
        Real.exp_log hd₀] at hExp
      have hOld := abs_scaledOpenPathCompensatedDensity_sub_le_widenedGaussian hr₀ hr₁ hW hL hA.le hT.le
        (hRad.trans (mul_le_mul_of_nonneg_left hRT hs.le)) hL₀ (hCubic r r T hr hr hT.le (hTρ.trans hρ₁))
        hb₀₁ hx.1
      change |d x - g x| ≤ Real.exp D₀ * openPathWidenedGaussianWeight r b₀ x - g x at hOld
      have hD : d x ≤ Real.exp D₀ * openPathWidenedGaussianWeight r b₀ x := by
        linarith only [(le_abs_self (d x - g x)).trans hOld]
      refine hExp.trans ((mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le).trans ?_)
      change Real.exp (η + C * δ * X) * (Real.exp D₀ * openPathWidenedGaussianWeight r b₀ x) ≤
        Real.exp (η + D₀) * openPathWidenedGaussianWeight r b x
      rw [openPathWidenedGaussianWeight_eq_exp r b₀ hb₀₁, openPathWidenedGaussianWeight_eq_exp r b (hb'.trans (by norm_num))]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      let Q := x ⬝ᵥ (openPathFlatPrecision r n *ᵥ x)
      have hQ : a * X ≤ Q := openPathFlatPrecision_quadratic_ge hr₀ hr₁.le n x
      have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hCδ : C * δ * X ≤ C * T * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hδR.trans hRT) hC.le) hX
      have hFactor : (b - b₀) / 2 * a = C * T := by
        unfold b b₀ β openPathLocalPrecisionDecrease
        change (((2 * (A + C) + L) / a) * T - ((2 * A + L) / a) * T) / 2 * a = _
        field_simp [ha.ne']
        ring
      have h' := mul_le_mul_of_nonneg_left hQ (div_nonneg (sub_nonneg.mpr hbb) (by norm_num : (0 : ℝ) ≤ 2))
      rw [← mul_assoc, hFactor] at h'
      change _ + (D₀ + (-(1 - b₀) * Q / 2)) ≤ η + D₀ + (-(1 - b) * Q / 2)
      linarith only [hCδ, h', show (b - b₀) / 2 * Q = b * Q / 2 - b₀ * Q / 2 by ring]
    have hPoint (x : Fin (n + 1) → ℝ) (hx : x ∈ U) : f x ≤ Real.exp (η + D) * E x := by
      have hSum : (∑ i, |x i|) ≤ M * (s * T) := by
        calc
          _ ≤ ∑ _i : Fin (n + 1), s * T :=
            Finset.sum_le_sum fun i _ ↦ mem_openPathIncrementCube.mp hx.1 i
          _ = _ := by simp [M]
      have hTilt : t * (s⁻¹ * ∑ i, |x i|) ≤ t * M * T := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hs.le)) ht).trans_eq ?_
        field_simp [hs.ne']
      change f₀ x * Real.exp (t * (s⁻¹ * ∑ i, |x i|)) ≤ _
      refine (mul_le_mul (hPoint₀ x hx) (Real.exp_le_exp.mpr hTilt)
        (Real.exp_pos _).le (by unfold E openPathWidenedGaussianWeight openPathFlatGaussianWeight; positivity)).trans_eq ?_
      rw [mul_right_comm, ← Real.exp_add]
      congr 2
      unfold D D₀
      ring
    have hEI : Integrable E := integrable_openPathWidenedGaussianWeight hr₀ hr₁ (hb'.trans_lt (by norm_num)) n
    have hF := setIntegral_mono_on hf.integrableOn
      (hEI.const_mul (Real.exp (η + D))).integrableOn hU hPoint
    change (∫ x in U, f x) ≤ ∫ x in U, Real.exp (η + D) * E x at hF
    rw [integral_const_mul] at hF
    have hSet : (∫ x in U, E x) ≤ (∫ x in (openPathIncrementCube n (s * S))ᶜ, E x) :=
      setIntegral_mono_set hEI.integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        Set.inter_subset_right.eventuallyLE
    have hTail := setIntegral_openPathWidenedGaussianWeight_cube_compl_le hr₀ hr₁ hb hb'
      (mul_nonneg hs.le hS.le) n
    have hMass : (∫ x in U, f x) ≤
        (2 * M * Real.exp (η + K * M * T - a * W * S ^ 2 / 4)) * Z := by
      refine hF.trans ((mul_le_mul_of_nonneg_left (hSet.trans hTail) (Real.exp_pos _).le).trans_eq ?_)
      rw [show Real.exp (η + D) * (2 * M * Real.exp (b * M - a * (s * S) ^ 2 / 4) * Z) =
        2 * M * (Real.exp (η + D) * Real.exp (b * M - a * (s * S) ^ 2 / 4)) * Z by ring, ← Real.exp_add,
        mul_pow, Real.sq_sqrt hW.le]
      congr 3
      unfold D K b
      ring
    have hKT : K * M * T ≤ a * W * S ^ 2 / 16 := by
      calc
        _ ≤ (2 * K * M) * S := (mul_le_mul_of_nonneg_left hTS (by positivity)).trans_eq (by ring)
        _ ≤ (a * W * R / 16) * S := mul_le_mul_of_nonneg_right hPad hS.le
        _ ≤ (a * W * S / 16) * S := by gcongr
        _ = _ := by ring
    have hη : η ≤ a * W * S ^ 2 / 16 := by
      have hScale : 0 < s * R := mul_pos hs hR
      have hWS : 0 < W * R ^ 2 := by positivity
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
      have hTot : η ≤ (765000 * δ / (W * R ^ 2) + 2 * B / (s * R)) * (W * S ^ 2) := by
        unfold η
        rw [add_mul]
        exact add_le_add hConst hLinear
      exact hTot.trans ((mul_le_mul_of_nonneg_right hAbs (by positivity)).trans_eq (by ring))
    refine hMass.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity)) hZ.le)
    linarith only [hη, hKT, show a * W * S ^ 2 / 8 = a * W / 8 * S ^ 2 by ring]

  · have he : -(a * W / 8 * R ^ 2) = -(a * W * R ^ 2 / 8) := by ring
    rw [he]

theorem exists_scaledOpenKernelHomogeneousDensity_between_cubes_le_widened :
    ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧
      ∀ {k n : ℕ}, 100 ≤ k → ∀ (z : ℂ) {R B : ℝ},
        let W : ℝ := (k + 2 : ℕ)
        let a : ℝ := 2 * (1 - 2 / 5) / 9
        let M : ℝ := (n + 1 : ℕ)
        let q := ‖z‖ ^ 2
        q ≤ 21 / 50 → 0 < R → R ≤ ρ → 1 ≤ Real.sqrt W * R →
        2 * K * M ≤ a * W * R / 16 →
        0 ≤ B → Real.sqrt W * |q - 2 / 5| ≤ B →
        |q - 2 / 5| ≤ R →
        765000 * |q - 2 / 5| / (W * R ^ 2) + 2 * B / (Real.sqrt W * R) ≤ a / 16 →
        let e := Real.exp (-(a * W * R ^ 2 / 8))
        (∫ x in openPathIncrementCube n (Real.sqrt W * ρ) ∩ (openPathIncrementCube n (Real.sqrt W * R))ᶜ,
          scaledOpenKernelHomogeneousDensity k z x) ≤
          (2 * M * e / (1 - e)) * (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x) := by
  obtain ⟨K, hK, ρ, hρ, hρ₁, hShell⟩ :=
    exists_scaledOpenKernelHomogeneousDensity_mul_exp_absSum_between_cubes_le_widened 0 le_rfl
  refine ⟨K, hK, ρ, hρ, hρ₁, ?_⟩
  intro k n hk z R B W a M q hq hR hRρ hRad hPad hB hBq hδR hAbs e
  have hInt : Integrable (fun x : Fin (n + 1) → ℝ ↦ scaledOpenKernelHomogeneousDensity k z x *
      Real.exp (0 * ((Real.sqrt W)⁻¹ * ∑ i, |x i|))) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      integrable_scaledOpenKernelHomogeneousDensity (n := n) k z
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    hShell hk z hq hR hRρ hRad hPad hB hBq hδR hAbs hInt

end NHBandPoisson
