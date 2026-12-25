module

public import NHBandPoisson.RingSmoothClippedEnergyGradient

/-! The clipped nonlinear ring energy has a derivative Lipschitz
constant of order the cutoff radius, uniformly in the ring length. -/

@[expose] public noncomputable section

open scoped BigOperators InnerProductSpace

namespace NHBandPoisson

private theorem deriv_openPathSmoothScaledClip_eq {W T : ℝ} (x : ℝ) :
    deriv (openPathSmoothScaledClip W T) x =
      (Real.sqrt W)⁻¹ * deriv (openPathSmoothClipCoordinate T) x := by
  exact (((contDiff_openPathSmoothClipCoordinate T).differentiable (by norm_num) x).hasDerivAt.const_mul _).deriv

theorem exists_norm_fderiv_ringSmoothClippedEnergyLogRatio_sub_le :
    ∃ C > (0 : ℝ), ∀ {ℓ : ℕ} {q W T : ℝ}, 0 ≤ q → q ≤ 1 → 0 < W → 0 < T →
      2 * T ≤ Real.sqrt W → ∀ (x y : EuclideanSpace ℝ (Fin ℓ)),
      ‖fderiv ℝ (ringSmoothClippedEnergyLogRatio q W T) x -
        fderiv ℝ (ringSmoothClippedEnergyLogRatio q W T) y‖ ≤ (C * T / Real.sqrt W) * ‖x - y‖ := by
  obtain ⟨A, hA, hLocal⟩ := exists_localScoreRemainder_lipschitz
  obtain ⟨B, hB, hQuad⟩ := exists_localScore_quadratic_error
  let K := 2 * A + 16 * B
  have hK : 0 < K := by unfold K; positivity
  refine ⟨3 * K, by positivity, ?_⟩
  intro ℓ q W T hq hq' hW hT hWT x y
  let E := EuclideanSpace ℝ (Fin ℓ)
  let F := ringSmoothClippedEnergyLogRatio (ℓ := ℓ) q W T
  let e := finRotate ℓ
  let s := Real.sqrt W
  let r := 2 * T / s
  let S := openPathSmoothScaledClip W T
  let p (v : E) (i : Fin ℓ) : ℝ × ℝ × ℝ := (S (v (e.symm i)), S (v i), S (v (e i)))
  let c (v : E) (i : Fin ℓ) := -W * localScoreRemainder q (p v i) * deriv S (v i)
  let d (i : Fin ℓ) := |x i - y i|
  let D (i : Fin ℓ) := d (e.symm i) + d i + d (e i)
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hs₂ : s ^ 2 = W := Real.sq_sqrt hW.le
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one hs).mpr hWT
  have hS (t : ℝ) : |S t| ≤ r := by
    unfold S openPathSmoothScaledClip
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact (mul_le_mul_of_nonneg_left ((abs_openPathSmoothClipCoordinate_le hT t).trans (min_le_right _ _))
      (inv_nonneg.mpr hs.le)).trans_eq (by unfold r; ring)
  have hS₁ (t : ℝ) : |deriv S t| ≤ s⁻¹ := by
    rw [show deriv S t = _ from deriv_openPathSmoothScaledClip_eq t, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact (mul_le_mul_of_nonneg_left (abs_deriv_openPathSmoothClipCoordinate_le hT t)
      (inv_nonneg.mpr hs.le)).trans_eq (mul_one _)
  have hS₂ (u v : ℝ) : |deriv S u - deriv S v| ≤ (4 / T) / s * |u - v| := by
    unfold S
    rw [deriv_openPathSmoothScaledClip_eq, deriv_openPathSmoothScaledClip_eq, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hs)]
    exact (mul_le_mul_of_nonneg_left (abs_deriv_openPathSmoothClipCoordinate_sub_le hT u v)
      (inv_nonneg.mpr hs.le)).trans_eq (by unfold s; ring)
  have hStep (i : Fin ℓ) : |S (x i) - S (y i)| ≤ d i / s := by
    unfold S openPathSmoothScaledClip
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact (mul_le_mul_of_nonneg_left (abs_openPathSmoothClipCoordinate_sub_le hT _ _)
      (inv_nonneg.mpr hs.le)).trans_eq (by unfold d; ring)
  have hNorm (v : E) (i : Fin ℓ) : ‖p v i‖ ≤ r := by
    simp only [p, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (hS _) (max_le (hS _) (hS _))
  have hd (i : Fin ℓ) : 0 ≤ d i := abs_nonneg _
  have hD (i : Fin ℓ) : 0 ≤ D i := add_nonneg (add_nonneg (hd _) (hd _)) (hd _)
  have hDiff (i : Fin ℓ) : ‖p x i - p y i‖ ≤ D i / s := by
    change ‖(S (x (e.symm i)) - S (y (e.symm i)), S (x i) - S (y i), S (x (e i)) - S (y (e i)))‖ ≤ _
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    all_goals
      apply (hStep _).trans
      apply div_le_div_of_nonneg_right _ hs.le
      unfold D
      linarith only [hd (e.symm i), hd i, hd (e i)]
  have hCoef (i : Fin ℓ) : |c x i - c y i| ≤ (K * T / s) * D i := by
    let u := localScoreRemainder q (p x i)
    let v := localScoreRemainder q (p y i)
    let a := deriv S (x i)
    let b := deriv S (y i)
    have huv : |u - v| ≤ A * r * (D i / s) :=
      (hLocal hq hq' hr hr' (hNorm x i) (hNorm y i)).trans
        (mul_le_mul_of_nonneg_left (hDiff i) (by positivity))
    have hv : |v| ≤ B * r ^ 2 := hQuad q _ _ _ r hq hq' hr hr' (hS _) (hS _) (hS _)
    change |-W * u * a - -W * v * b| ≤ _
    rw [show -W * u * a - -W * v * b = -W * ((u - v) * a + v * (a - b)) by ring,
      abs_mul, abs_neg, abs_of_pos hW]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hW.le).trans ?_
    simp only [abs_mul]
    have hFirst := mul_le_mul huv (hS₁ (x i)) (abs_nonneg _) (by positivity : 0 ≤ A * r * (D i / s))
    have hSecond := mul_le_mul hv (hS₂ (x i) (y i)) (abs_nonneg _) (by positivity : 0 ≤ B * r ^ 2)
    refine (mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) hW.le).trans ?_
    calc
      _ = (2 * A * T / s) * D i + (16 * B * T / s) * d i := by
        unfold r d
        rw [← hs₂]
        field_simp [hs.ne', hT.ne']
        ring
      _ ≤ (2 * A * T / s) * D i + (16 * B * T / s) * D i := by
        apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by positivity))
        unfold D
        linarith only [hd (e.symm i), hd (e i)]
      _ = _ := by unfold K; ring
  let v : E := WithLp.toLp 2 (fun i ↦ c x i - c y i)
  have hDeriv (z : E) : fderiv ℝ F z = InnerProductSpace.toDual ℝ E (WithLp.toLp 2 (c z)) := by
    ext u
    rw [fderiv_ringSmoothClippedEnergyLogRatio_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, c, p, S, localScoreRemainder, periodicScore, flatScoreLinear_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hV : fderiv ℝ F x - fderiv ℝ F y = InnerProductSpace.toDual ℝ E v := by
    rw [hDeriv, hDeriv, ← map_sub]
    rfl
  change ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ _
  rw [hV, LinearIsometryEquiv.norm_map]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hSq (i : Fin ℓ) : v i ^ 2 ≤ 3 * (K * T / s) ^ 2 * (d (e.symm i) ^ 2 + d i ^ 2 + d (e i) ^ 2) := by
    have hC := pow_le_pow_left₀ (abs_nonneg _) (hCoef i) 2
    rw [sq_abs, mul_pow] at hC
    refine hC.trans ?_
    rw [mul_comm (3 : ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold D
    nlinarith only [sq_nonneg (d (e.symm i) - d i), sq_nonneg (d (e.symm i) - d (e i)),
      sq_nonneg (d i - d (e i))]
  refine (Finset.sum_le_sum fun i _ ↦ hSq i).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,
    Equiv.sum_comp e (fun i ↦ d i ^ 2), Equiv.sum_comp e.symm (fun i ↦ d i ^ 2)]
  have hSum : (∑ i, d i ^ 2) = ∑ i, ((x - y : E) i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    unfold d
    rw [sq_abs]
    rfl
  rw [hSum]
  ring

end NHBandPoisson
