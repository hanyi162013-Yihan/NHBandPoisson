module

public import NHBandPoisson.GaussianProjectionShiftStability
public import NHBandPoisson.CenteredExponentialWeight
public import NHBandPoisson.ExponentialTiltSecondMoment
public import Mathlib.Probability.Independence.Integration

/-! A smooth bounded Gibbs tilt with a small derivative Lipschitz
constant and centered directional derivative changes bounded
observables of that Gaussian coordinate by a vanishing amount. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff InnerProductSpace ProbabilityTheory

namespace NHBandPoisson

private def cappedExp (a t : ℝ) : ℝ := Real.exp (min t a)

private theorem abs_cappedExp_sub_le (a s t : ℝ) :
    |cappedExp a s - cappedExp a t| ≤ Real.exp a * |s - t| := by
  have h := (convex_Iic a).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (Real.hasDerivAt_exp x).differentiableAt)
    (fun x (hx : x ≤ a) ↦ by
      rw [(Real.hasDerivAt_exp x).deriv, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hx)
    (show min t a ∈ Iic a from min_le_right _ _) (show min s a ∈ Iic a from min_le_right _ _)
  have h' : |cappedExp a s - cappedExp a t| ≤ Real.exp a * |min s a - min t a| := by
    simpa only [cappedExp, Real.norm_eq_abs] using h
  refine h'.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (abs_min_sub_min_le_max s a t a).trans (by simp)

private theorem abs_exp_sub_cappedExp_le (a t : ℝ) :
    |Real.exp t - cappedExp a t| ≤ Real.exp (2 * t) / Real.exp a := by
  rcases le_total t a with h | h
  · simp only [cappedExp, min_eq_left h, sub_self, abs_zero]
    positivity
  · unfold cappedExp
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    have h₀ := Real.exp_le_exp.mpr h
    have h₁ : Real.exp t ≤ Real.exp (2 * t) / Real.exp a := by
      rw [two_mul, Real.exp_add, le_div_iff₀ (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le
    exact (sub_le_self _ (Real.exp_pos _).le).trans h₁

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private theorem norm_integral_unitInner_tilted_stdGaussian_sub_le {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    {K : ℝ} (hK : 0 < K)
    (hLip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖)
    (v : E) (hv : ‖v‖ = 1) (hMean : ∫ x, fderiv ℝ f x v ∂stdGaussian E = 0)
    {J : ℝ} (hJ : (∫ x, Real.exp (2 * (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E) ≤ J)
    (a : ℝ) (ψ : ℝ → ℂ) (hψ : Measurable ψ) (hψB : ∀ t, ‖ψ t‖ ≤ 1) :
    ‖(∫ x, ψ (innerSL ℝ v x) ∂(stdGaussian E).tilted f) -
        ∫ x, ψ (innerSL ℝ v x) ∂stdGaussian E‖ ≤
      2 * (J / Real.exp a + Real.exp a * ((5 / 2 + 2 * Real.exp (1 + Real.pi ^ 2 / 8)) * K)) := by
  let μ := stdGaussian E
  let m := ∫ y, f y ∂μ
  let F (x : E) := f x - m
  let e (x : E) := Real.exp (F x)
  let Z := ∫ x, e x ∂μ
  let R := gaussianRankOneResidual v
  let L := innerSL ℝ v
  let G (x : E) := cappedExp a (F (R x))
  let φ (x : E) := ψ (L x)
  let c := ∫ x, φ x ∂μ
  let ρ (x : E) := φ x - c
  let C := 5 / 2 + 2 * Real.exp (1 + Real.pi ^ 2 / 8)
  have hF : Measurable F := hf.continuous.measurable.sub_const m
  have hFB (x : E) : |F x| ≤ M + |m| := (abs_sub _ _).trans (add_le_add (hM x) le_rfl)
  have he : Measurable e := hF.exp
  have heB (x : E) : |e x| ≤ Real.exp (M + |m|) :=
    (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr ((le_abs_self _).trans (hFB x)))
  have hG : Measurable G := ((hF.comp R.continuous.measurable).min measurable_const).exp
  have hGB (x : E) : |G x| ≤ Real.exp a :=
    (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr (min_le_right _ _))
  have hφ : Measurable φ := hψ.comp L.continuous.measurable
  have hρ : Measurable ρ := hφ.sub_const c
  have hφI (ν : Measure E) [IsFiniteMeasure ν] : Integrable φ ν :=
    ⟨hφ.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _ fun x ↦ hψB (L x))⟩
  have hc : ‖c‖ ≤ 1 := (norm_integral_le_integral_norm φ).trans
    ((integral_mono (hφI μ).norm (integrable_const _) (fun x ↦ hψB (L x))).trans_eq (by simp))
  have hρB (x : E) : ‖ρ x‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hψB (L x)) hc).trans_eq (by norm_num))
  have hρI (ν : Measure E) [IsFiniteMeasure ν] : Integrable ρ ν := (hφI ν).sub (integrable_const _)
  have hρ₀ : ∫ x, ρ x ∂μ = 0 := by
    unfold ρ
    rw [integral_sub (hφI μ) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hZ : 1 ≤ Z := one_le_integral_exp_centered_of_bounded μ hf.continuous.measurable hM
  have hZI : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
  have hEI : Integrable e μ := integrable_exp_of_measurable_abs_le hF hFB
  have hTilt : μ.tilted f = μ.tilted F := (tilt_sub_const_eq μ f m).symm
  let : IsProbabilityMeasure (μ.tilted F) := isProbabilityMeasure_tilted hEI
  have hInd : IndepFun G ρ μ :=
    (indepFun_stdGaussian_rankOneResidual_unitInner v hv).comp
      ((hF.min measurable_const).exp) (hψ.sub_const c)
  have hProd : (∫ x, G x • ρ x ∂μ) = 0 := by
    rw [hInd.integral_fun_smul_eq_smul_integral hG.aestronglyMeasurable hρ.aestronglyMeasurable,
      hρ₀, smul_zero]
  have hBdd (H : E → ℝ) (hH : Measurable H) {D : ℝ} (hD : ∀ x, |H x| ≤ D) :
      Integrable (fun x ↦ H x • ρ x) μ := by
    refine ⟨(hH.smul hρ).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := D * 2) ?_⟩
    exact ae_of_all _ fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hD x) (hρB x) (norm_nonneg _) ((abs_nonneg _).trans (hD x))
  have hW (x : E) : |e x - G x| ≤ Real.exp (2 * F x) / Real.exp a +
      Real.exp a * |f x - f (R x)| := by
    let b := cappedExp a (F x)
    have hDiff : |b - G x| ≤ Real.exp a * |f x - f (R x)| := by
      have h := abs_cappedExp_sub_le a (F x) (F (R x))
      have hx : F x - F (R x) = f x - f (R x) := by unfold F; ring
      rwa [hx] at h
    rw [show e x - G x = (e x - b) + (b - G x) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_exp_sub_cappedExp_le a (F x)) hDiff)
  have hWI : Integrable (fun x ↦ |e x - G x|) μ :=
    (integrable_of_measurable_abs_le (he.sub hG) (fun x ↦ (abs_sub _ _).trans (add_le_add (heB x) (hGB x)))).norm
  have hF₂ : Integrable (fun x ↦ Real.exp (2 * F x)) μ :=
    integrable_exp_of_measurable_abs_le (M := 2 * (M + |m|)) (hF.const_mul (2 : ℝ)) fun x ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hFB x) (by norm_num)
  have hProjI : Integrable (fun x ↦ |f x - f (R x)|) μ :=
    (integrable_of_measurable_abs_le (hf.continuous.measurable.sub
      (hf.continuous.measurable.comp R.continuous.measurable)) (M := 2 * M)
      (fun x ↦ (abs_sub _ _).trans ((add_le_add (hM x) (hM (R x))).trans_eq (by ring)))).norm
  have hWI' : (∫ x, |e x - G x| ∂μ) ≤ J / Real.exp a + Real.exp a * (C * K) := by
    have h := integral_mono hWI ((hF₂.div_const _).add (hProjI.const_mul _)) hW
    change (∫ x, |e x - G x| ∂μ) ≤
      ∫ x, Real.exp (2 * F x) / Real.exp a + Real.exp a * |f x - f (R x)| ∂μ at h
    rw [integral_add (hF₂.div_const _) (hProjI.const_mul _), integral_div, integral_const_mul] at h
    exact h.trans (add_le_add (div_le_div_of_nonneg_right hJ (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (integral_abs_sub_gaussianRankOneResidual_le hf hM hK hLip v hv hMean) (Real.exp_pos _).le))
  change ‖(∫ x, φ x ∂μ.tilted f) - c‖ ≤ _
  rw [hTilt]
  have hCenter : (∫ x, φ x ∂μ.tilted F) - c = ∫ x, ρ x ∂μ.tilted F := by
    unfold ρ
    rw [integral_sub (hφI _) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hCenter, integral_tilted]
  have hWeight (x : E) : (Real.exp (F x) / ∫ y, Real.exp (F y) ∂μ) • ρ x = Z⁻¹ • (e x • ρ x) := by
    rw [← mul_smul]
    change (e x / Z) • ρ x = _
    rw [div_eq_inv_mul]
  simp_rw [hWeight]
  rw [integral_smul]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hZ))]
  refine (mul_le_mul_of_nonneg_right hZI (norm_nonneg _)).trans ?_
  rw [one_mul, ← sub_zero (∫ x, e x • ρ x ∂μ), ← hProd,
    ← integral_sub (hBdd e he heB) (hBdd G hG hGB)]
  simp only [← sub_smul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (hBdd (e - G) (he.sub hG) (fun x ↦ (abs_sub _ _).trans (add_le_add (heB x) (hGB x)))).norm
  have hBound := integral_mono hi (hWI.const_mul (2 : ℝ)) (fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hρB x) (abs_nonneg _)).trans_eq (mul_comm _ _))
  rw [integral_const_mul] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_left hWI' (by norm_num))

theorem norm_integral_dual_tilted_stdGaussian_sub_le {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    {K : ℝ} (hK : 0 < K)
    (hLip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖)
    (hMean : ∀ v, ∫ x, fderiv ℝ f x v ∂stdGaussian E = 0)
    {J : ℝ} (hJ₀ : 0 ≤ J)
    (hJ : (∫ x, Real.exp (2 * (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E) ≤ J)
    (a : ℝ) (L : E →L[ℝ] ℝ) (ψ : ℝ → ℂ) (hψ : Measurable ψ) (hψB : ∀ t, ‖ψ t‖ ≤ 1) :
    ‖(∫ x, ψ (L x) ∂(stdGaussian E).tilted f) - ∫ x, ψ (L x) ∂stdGaussian E‖ ≤
      2 * (J / Real.exp a + Real.exp a * ((5 / 2 + 2 * Real.exp (1 + Real.pi ^ 2 / 8)) * K)) := by
  let w := (InnerProductSpace.toDual ℝ E).symm L
  have hL : (innerSL ℝ w) = L := (InnerProductSpace.toDual ℝ E).apply_symm_apply L
  by_cases hw : w = 0
  · have hZ : L = 0 := by simpa [hw] using hL.symm
    let : IsProbabilityMeasure ((stdGaussian E).tilted f) :=
      isProbabilityMeasure_tilted (integrable_exp_of_measurable_abs_le hf.continuous.measurable hM)
    simp only [hZ, zero_apply, integral_const, probReal_univ, one_smul, sub_self, norm_zero]
    positivity
  let v := ‖w‖⁻¹ • w
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw'), inv_mul_cancel₀ hw'.ne']
  have hP (x : E) : ‖w‖ * innerSL ℝ v x = L x := by
    rw [← hL]
    change ‖w‖ * ⟪‖w‖⁻¹ • w, x⟫_ℝ = ⟪w, x⟫_ℝ
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hw'.ne', one_mul]
  simpa only [hP] using norm_integral_unitInner_tilted_stdGaussian_sub_le hf hM hK hLip v hv (hMean v) hJ a
    (fun u ↦ ψ (‖w‖ * u)) (hψ.comp (measurable_const.mul measurable_id)) (fun u ↦ hψB _)

end NHBandPoisson
