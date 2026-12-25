module

public import NHBandPoisson.OpenKernelClippedLogRatioCenter
public import NHBandPoisson.OpenPathCenteredLinearWeight

/-! The centered shell estimate allows a further exponential weight whose
Gaussian fourth exponential moment is bounded. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_scaledOpenKernelHomogeneousDensity_centered_gaussian_shell_mul_exp_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ {n k : ℕ}, 100 ≤ k → ∀ z : ℂ, ‖z‖ ^ 2 ≤ 21 / 50 →
      let W : ℝ := (k + 2 : ℕ)
      let s := Real.sqrt W
      let M : ℝ := (n + 1 : ℕ)
      let a : ℝ := 2 * (1 - 2 / 5) / 9
      s * |‖z‖ ^ 2 - 2 / 5| ≤ B → ∀ {S T : ℝ}, 0 ≤ S → 1 ≤ T → T ≤ s →
      ∀ P : (Fin (n + 1) → ℝ) → ℝ, Measurable P →
      let v := openKernelBoundaryTiltVector n W (‖z‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 n).map (fun x ↦ x.ofLp)
      Integrable (fun x ↦ Real.exp (4 * (v ⬝ᵥ x + P x))) μ →
      ∀ J : ℝ, (∫ x, Real.exp (4 * (v ⬝ᵥ x + P x)) ∂μ) ≤ Real.exp (4 * J) →
      let U := openPathIncrementCube n T ∩ (openPathIncrementCube n S)ᶜ
      let c := Real.exp (-openKernelClippedLogRatioCenter n k z T)
      let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      (∫ x in U, c * scaledOpenKernelHomogeneousDensity k z x * Real.exp (P x)) / Z ≤
        2 * M * Real.exp (K * (M * T ^ 4 / W) + J - a * S ^ 2 / 4) := by
  let q : ℝ := 2 / 5
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  obtain ⟨C, hC, hL⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
  obtain ⟨D, hD, hBound⟩ := exists_openPathFlatGaussian_centered_exp_weight_sq_le
    (q := q) (by norm_num [q]) (by norm_num [q])
  let K := 4 * (C * D) ^ 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro n k hk z hz W s M a hR S T hS hT hTs P hP v μ hVI J hVM U c Z
  let X := Fin (n + 1) → ℝ
  let F := openKernelClippedHomogeneousLogRatio (n := n) k z T
  let m := openKernelClippedLogRatioCenter n k z T
  let L := C * T ^ 2 / s
  let H (x : X) := v ⬝ᵥ x + P x
  let ψ (x : X) := Real.exp (F x - m + H x)
  let g := openPathFlatGaussianWeight (n := n) q
  have hW : 0 < W := by unfold W; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hF : Measurable F := measurable_openKernelClippedHomogeneousLogRatio _ _ _ _
  have hH : Measurable H := (show Measurable (fun x ↦ v ⬝ᵥ x) from by unfold dotProduct; fun_prop).add hP
  have hψ : Measurable ψ := ((hF.sub_const m).add hH).exp
  have hψ₀ (x : X) : 0 ≤ ψ x := (Real.exp_pos _).le
  have hL₀ : 0 ≤ L := by unfold L; positivity
  obtain ⟨hLip, hAbs⟩ := hL (n := n) hk z hz hR hT hTs
  have hAbs' (x : X) : |F x| ≤ 765000 * |‖z‖ ^ 2 - 2 / 5| + L * (M * T) := by
    refine (hAbs x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hL₀))
    calc
      _ ≤ ∑ _i : Fin (n + 1), T := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = _ := by simp [M]
  have hψ₂ := hBound F hF hAbs' hL₀ hLip H hH hVI
  have hU : MeasurableSet U := (measurableSet_openPathIncrementCube _ _).inter
    (measurableSet_openPathIncrementCube _ _).compl
  have hCS := (openPathFlatGaussian_weighted_setIntegral_le hq hq' hU hψ hψ₀ hψ₂.1).2
  have hEq : (∫ x in U, c * scaledOpenKernelHomogeneousDensity k z x * Real.exp (P x)) =
      ∫ x in U, g x * ψ x := by
    apply setIntegral_congr_fun hU
    intro x hx
    change c * scaledOpenKernelHomogeneousDensity k z x * Real.exp (P x) = g x * ψ x
    rw [scaledOpenKernelHomogeneousDensity_eq_exp_clippedLogRatio_mul z hx.1]
    change Real.exp (-m) * (Real.exp (F x) * (g x * Real.exp (v ⬝ᵥ x))) * Real.exp (P x) =
      g x * Real.exp (F x - m + (v ⬝ᵥ x + P x))
    rw [Real.exp_add (F x - m), Real.exp_add (v ⬝ᵥ x), Real.exp_sub, Real.exp_neg]
    ring
  have hTail := measureReal_openPathFlatQuadraticIncrementLaw_map_ofLp_cube_compl_le hq hq'
    zero_lt_one hS n
  rw [one_mul] at hTail
  have hC' : μ.real U ≤ 2 * M * Real.exp (-(a * S ^ 2 / 2)) :=
    (measureReal_mono inter_subset_right (h₂ := by
      let _ : IsProbabilityMeasure μ := by
        unfold μ
        rw [openPathFlatQuadraticIncrementLaw]
        exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
      exact measure_ne_top μ _)).trans hTail
  have hψBd : (∫ x, ψ x ^ 2 ∂μ) ≤ Real.exp (8 * M * (L * D) ^ 2 + 2 * J) := by
    have h := Real.sqrt_le_sqrt hVM
    rw [← Real.exp_half] at h
    refine hψ₂.2.trans ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hEq]
  refine hCS.trans ((mul_le_mul (Real.sqrt_le_sqrt hC') (Real.sqrt_le_sqrt hψBd)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
  rw [Real.sqrt_mul (by unfold M; positivity : 0 ≤ 2 * M), ← Real.exp_half, ← Real.exp_half]
  have hM : 1 ≤ 2 * M := by
    unfold M
    have h : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    linarith only [h]
  have hsqrt : Real.sqrt (2 * M) ≤ 2 * M :=
    (Real.sqrt_le_left (zero_le_one.trans hM)).mpr (le_self_pow₀ hM (by norm_num))
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold M; positivity)
  apply Real.exp_le_exp.mpr
  have hId : M * (L * D) ^ 2 = (C * D) ^ 2 * (M * T ^ 4 / W) := by
    unfold L
    rw [← show s ^ 2 = W from Real.sq_sqrt hW.le]
    field_simp [hs.ne']
  rw [show 8 * M * (L * D) ^ 2 = 8 * (M * (L * D) ^ 2) by ring, hId]
  unfold K
  exact le_of_eq (by ring)

end NHBandPoisson
