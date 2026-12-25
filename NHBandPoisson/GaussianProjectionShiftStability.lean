module

public import NHBandPoisson.GaussianRankOneProjection
public import NHBandPoisson.DifferentiableFunctionShiftError
public import NHBandPoisson.GaussianGradientExponentialMoment

/-! Removing a unit Gaussian coordinate changes a smooth energy by a
small mean amount when its derivative is Lipschitz with a small constant
and its average derivative in that direction is zero. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ContDiff ProbabilityTheory

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem integral_exp_stdGaussian_dual (L : E →L[ℝ] ℝ) :
    Integrable (fun x ↦ Real.exp (L x)) (stdGaussian E) ∧
      (∫ x, Real.exp (L x) ∂stdGaussian E) = Real.exp (‖L‖ ^ 2 / 2) := by
  have hMap : (stdGaussian E).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hI : Integrable Real.exp ((stdGaussian E).map L) := by
    rw [hMap]
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal) 1
  refine ⟨hI.comp_measurable L.continuous.measurable, ?_⟩
  rw [← integral_map L.continuous.measurable.aemeasurable Real.continuous_exp.measurable.aestronglyMeasurable, hMap]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal)) (1 : ℝ)
  simpa only [mgf, id_eq, one_mul, mul_one, zero_mul, zero_add, one_pow,
    Real.coe_toNNReal _ (sq_nonneg _)] using h

private theorem integral_exp_of_norm_fderiv_stdGaussian_le {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) {M : ℝ} (hB : ∀ x, |g x| ≤ M)
    (hD : ∀ x, ‖fderiv ℝ g x‖ ≤ 1) (t : ℝ) :
    (∫ x, Real.exp (t * (g x - ∫ y, g y ∂stdGaussian E)) ∂stdGaussian E) ≤
      Real.exp ((1 / 2) * (Real.pi / 2 * t) ^ 2) := by
  let C := (1 / 2 : ℝ) * (Real.pi / 2 * t) ^ 2
  let a (x : E) := C * ‖fderiv ℝ g x‖ ^ 2
  have ha (x : E) : 0 ≤ a x := by unfold a C; positivity
  have hCap (x : E) : a x ≤ C := by
    unfold a
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hD x)) (by unfold C; positivity)).trans_eq
      (mul_one _)
  have haM : Measurable a := ((hg.continuous_fderiv (by norm_num)).norm.pow 2).measurable.const_mul _
  have hI : Integrable (fun x ↦ Real.exp (a x)) (stdGaussian E) :=
    integrable_exp_of_measurable_abs_le haM (fun x ↦ (abs_of_nonneg (ha x)).trans_le (hCap x))
  have hRot := integral_exp_centered_gaussian_le_integral_exp_fderiv_sq
    (integral_id_stdGaussian (E := E)) hg hB
    (fun L ↦ ⟨(integral_exp_stdGaussian_dual L).1, (integral_exp_stdGaussian_dual L).2.le.trans_eq (by ring_nf)⟩) t hI
  exact hRot.trans ((integral_mono hI (integrable_const _) (fun x ↦ Real.exp_le_exp.mpr (hCap x))).trans_eq
    (by simp only [integral_const, probReal_univ, one_smul, C]))

theorem integral_abs_sub_gaussianRankOneResidual_le {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    {K : ℝ} (hK : 0 < K)
    (hLip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖)
    (v : E) (hv : ‖v‖ = 1) (hMean : ∫ x, fderiv ℝ f x v ∂stdGaussian E = 0) :
    (∫ x, |f x - f (gaussianRankOneResidual v x)| ∂stdGaussian E) ≤
      (5 / 2 + 2 * Real.exp (1 + Real.pi ^ 2 / 8)) * K := by
  let μ := stdGaussian E
  let D (x : E) := f (x + v) - f x
  let e (x : E) := fderiv ℝ f x v
  let g (x : E) := D x / K
  let z : E →L[ℝ] ℝ := innerSL ℝ v
  let R := gaussianRankOneResidual v
  have hf' := hf.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hD : ContDiff ℝ 1 D := (hf.comp (contDiff_id.add contDiff_const)).sub hf
  have hg : ContDiff ℝ 1 g := hD.div_const K
  have hTaylor (x : E) : |D x - e x| ≤ K := by
    simpa only [D, e, Real.norm_eq_abs, hv, one_pow, mul_one] using
      norm_shift_sub_fderiv_le hf' hK.le hLip x v
  have hDB (x : E) : |D x| ≤ 2 * M := (abs_sub _ _).trans (by linarith only [hM (x + v), hM x])
  have heB (x : E) : |e x| ≤ 2 * M + K := by
    have h := hTaylor x
    rw [abs_sub_comm] at h
    calc
      _ = |D x + (e x - D x)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hDB x) h)
  have heM : Continuous e := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDI : Integrable D μ := integrable_of_measurable_abs_le hD.continuous.measurable hDB
  have heI : Integrable e μ := integrable_of_measurable_abs_le heM.measurable heB
  have hmD : |∫ x, D x ∂μ| ≤ K := by
    have hEq : ∫ x, D x ∂μ = ∫ x, D x - e x ∂μ := by
      rw [integral_sub hDI heI]
      change _ = _ - ∫ x, fderiv ℝ f x v ∂stdGaussian E
      rw [hMean, sub_zero]
    rw [hEq, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono (hDI.sub heI).norm
      (integrable_const _) (fun x ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hTaylor x)).trans_eq (by simp))
  have hGDeriv (x : E) : fderiv ℝ g x = K⁻¹ • (fderiv ℝ f (x + v) - fderiv ℝ f x) := by
    have hShift := (hf' (x + v)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const v)
    have h := ((hShift.sub (hf' x).hasFDerivAt).const_smul K⁻¹).fderiv
    have hEq : (K⁻¹ • ((fun u ↦ f (u + v)) - f)) = g := by
      funext u
      change K⁻¹ * (f (u + v) - f u) = _
      unfold g D
      rw [div_eq_inv_mul]
    simp only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] at h
    rwa [hEq] at h
  have hGD (x : E) : ‖fderiv ℝ g x‖ ≤ 1 := by
    rw [hGDeriv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK)]
    exact (mul_le_mul_of_nonneg_left (hLip (x + v) x) (inv_nonneg.mpr hK.le)).trans_eq (by
      rw [add_sub_cancel_left, hv, mul_one, inv_mul_cancel₀ hK.ne'])
  have hGB (x : E) : |g x| ≤ 2 * M / K := by
    unfold g
    rw [abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right (hDB x) hK.le
  let m := ∫ x, g x ∂μ
  have hm : |m| ≤ 1 := by
    unfold m g
    rw [integral_div, abs_div, abs_of_pos hK]
    exact (div_le_one hK).mpr hmD
  let C := Real.exp (1 + Real.pi ^ 2 / 8)
  have hExp (t : ℝ) (ht : |t| = 1) :
      (∫ x, Real.exp (t * g x) ∂μ) ≤ C := by
    have ht₂ : t ^ 2 = 1 := by rw [← sq_abs, ht, one_pow]
    have h := integral_exp_of_norm_fderiv_stdGaussian_le hg hGB hGD t
    have hEq : (∫ x, Real.exp (t * g x) ∂μ) =
        Real.exp (t * m) * (∫ x, Real.exp (t * (g x - m)) ∂μ) := by
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [← Real.exp_add]
      congr 1
      ring
    have htM : t * m ≤ 1 := by simpa only [abs_mul, ht, one_mul] using (le_abs_self (t * m)).trans (by
      rw [abs_mul, ht, one_mul]; exact hm)
    rw [hEq]
    change _ ≤ Real.exp (1 + Real.pi ^ 2 / 8)
    rw [Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.mpr htM) (h.trans_eq ?_)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
    congr 1
    rw [mul_pow, ht₂, mul_one]
    ring
  have hgI₂ : Integrable (fun x ↦ g x ^ 2) μ := integrable_of_measurable_abs_le
    ((hg.continuous.pow 2).measurable) (M := (2 * M / K) ^ 2) (fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGB x) _)
  have hExpI (t : ℝ) : Integrable (fun x ↦ Real.exp (t * g x)) μ :=
    integrable_exp_of_measurable_abs_le (M := |t| * (2 * M / K)) (hg.continuous.measurable.const_mul t)
      (fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hGB x) (abs_nonneg _))
  have hgMoment : (∫ x, g x ^ 2 ∂μ) ≤ 4 * C := by
    have hPoint (u : ℝ) : u ^ 2 ≤ 2 * (Real.exp (1 * u) + Real.exp (-1 * u)) := by
      have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg u)
      norm_num at h ⊢
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu] at h
        linarith only [h, (Real.exp_pos (-u)).le, hu]
      · rw [abs_of_nonpos hu] at h
        linarith only [h, (Real.exp_pos u).le, hu]
    have h := integral_mono hgI₂ (((hExpI 1).add (hExpI (-1))).const_mul 2) (fun x ↦ hPoint (g x))
    change (∫ x, g x ^ 2 ∂μ) ≤ ∫ x, 2 * (Real.exp (1 * g x) + Real.exp (-1 * g x)) ∂μ at h
    rw [integral_const_mul, integral_add (hExpI 1) (hExpI (-1))] at h
    linarith only [h, hExp 1 (by norm_num), hExp (-1) (by norm_num)]
  have hzMap : μ.map z = gaussianReal 0 1 := stdGaussian_map_unitInner v hv
  have hzLp : MemLp z 2 μ :=
    (show MemLp id 2 (μ.map z) from hzMap.symm ▸ memLp_id_gaussianReal 2).comp_of_map z.continuous.measurable.aemeasurable
  have hzI₂ := (memLp_two_iff_integrable_sq z.continuous.measurable.aestronglyMeasurable).mp hzLp
  have hz₂ : (∫ x, z x ^ 2 ∂μ) = 1 := by
    have hVar := variance_dual_stdGaussian z
    rw [variance_eq_integral z.continuous.measurable.aemeasurable,
      integral_strongDual_stdGaussian z, innerSL_apply_norm, hv] at hVar
    simpa only [sub_zero, one_pow] using hVar
  have hPoint (x : E) :
      |f x - f (R x)| ≤ K * (2 * z x ^ 2 + g x ^ 2 / 2 + 1 / 2) := by
    have hT := norm_shift_smul_sub_smul_shift_le hf' hK.le hLip x v (-z x)
    rw [Real.norm_eq_abs, neg_sq, abs_neg, hv, one_pow, mul_one, smul_eq_mul, neg_mul] at hT
    have hR : x + (-z x) • v = R x := by
      rw [gaussianRankOneResidual_apply, neg_smul, sub_eq_add_neg]
      rfl
    rw [hR] at hT
    change |f (R x) - f x - -(z x * D x)| ≤ K * (z x ^ 2 + |z x|) at hT
    have hAux : |z x * D x| ≤ K * ((z x ^ 2 + g x ^ 2) / 2) := by
      rw [show D x = K * g x from by unfold g; field_simp [hK.ne'], ← mul_assoc,
        mul_comm (z x) K, mul_assoc, abs_mul, abs_of_pos hK, abs_mul]
      apply mul_le_mul_of_nonneg_left _ hK.le
      nlinarith only [sq_nonneg (|z x| - |g x|), sq_abs (z x), sq_abs (g x)]
    have hZAbs : |z x| ≤ (z x ^ 2 + 1) / 2 := by nlinarith only [sq_nonneg (|z x| - 1), sq_abs (z x)]
    rw [abs_sub_comm]
    calc
      _ = |(f (R x) - f x - -(z x * D x)) + -(z x * D x)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans <| by
        rw [abs_neg]
        nlinarith only [hT, hAux, mul_le_mul_of_nonneg_left hZAbs hK.le]
  have hLeft : Integrable (fun x ↦ |f x - f (R x)|) μ :=
    integrable_of_measurable_abs_le
      (continuous_abs.measurable.comp (hf.continuous.measurable.sub (hf.continuous.measurable.comp R.continuous.measurable)))
      (M := 2 * M) (fun x ↦ by rw [abs_abs]; exact (abs_sub _ _).trans (by linarith only [hM x, hM (R x)]))
  have hRight := (((hzI₂.const_mul (2 : ℝ)).add (hgI₂.div_const 2)).add (integrable_const (1 / 2 : ℝ))).const_mul K
  have h := integral_mono hLeft hRight hPoint
  change (∫ x, |f x - f (R x)| ∂μ) ≤ ∫ x, K * (2 * z x ^ 2 + g x ^ 2 / 2 + 1 / 2) ∂μ at h
  have hAdd := integral_add ((hzI₂.const_mul (2 : ℝ)).add (hgI₂.div_const 2)) (integrable_const (1 / 2 : ℝ))
  simp only [Pi.add_apply] at hAdd
  rw [integral_const_mul, hAdd, integral_add (hzI₂.const_mul _) (hgI₂.div_const _),
    integral_const_mul, integral_div, integral_const, hz₂, probReal_univ, one_smul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left ?_ hK.le).trans_eq (show K * (5 / 2 + 2 * C) = _ by unfold C; ring))
  linarith only [hgMoment]

end NHBandPoisson
