module

public import NHBandPoisson.GaussianQuadraticLebesgueVolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Pass a Gaussian expectation to the unnormalized quadratic
Lebesgue integral without changing its reference volume. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_crossoverGaussianQuadratic_weighted {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {W : ℝ} (hW : 0 < W)
    (G : EuclideanSpace ℝ I → ℝ≥0∞) (hG : Measurable G) :
    let f (x : I → ℝ) := ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x)))
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) ((2*W)⁻¹ • A⁻¹)
    (∫⁻ x : I → ℝ, G (toLp 2 x) * f x) =
      (∫⁻ x, G x ∂μ) * ∫⁻ x, f x := by
  intro f μ
  let K : Matrix I I ℝ := (2*W)⁻¹ • A⁻¹
  have hK : K.PosDef := hA.inv.smul (by positivity)
  have hA' := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hInv : K⁻¹ = (2*W) • A := by
    apply Matrix.inv_eq_left_inv
    unfold K
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv A hA', smul_smul,
      mul_inv_cancel₀ (by positivity : 2*W ≠ 0), one_smul]
  obtain ⟨C,hC,hDensity⟩ := exists_multivariateGaussian_zero_eq_precisionDensity hK
  let c := ENNReal.ofReal C
  have hFin : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf : Measurable f := by
    unfold f dotProduct Matrix.mulVec
    fun_prop
  have hMeasure : μ = volume.withDensity (fun x : EuclideanSpace ℝ I ↦ c * f x.ofLp) := by
    calc
      μ = _ := hDensity
      _ = _ := by
        congr 1
        funext x
        unfold c f
        rw [← ENNReal.ofReal_mul hC.le, hInv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        congr 2
        ring
  have hMP : MeasurePreserving (@ofLp 2 (I → ℝ))
      (volume : Measure (EuclideanSpace ℝ I)) volume := PiLp.volume_preserving_ofLp I
  let Z := ∫⁻ x, f x
  let J := ∫⁻ x : I → ℝ, G (toLp 2 x) * f x
  have hF : Measurable (fun x : EuclideanSpace ℝ I ↦ c * f x.ofLp) :=
    measurable_const.mul (hf.comp hMP.measurable)
  have hRead (H : EuclideanSpace ℝ I → ℝ≥0∞) (hH : Measurable H) :
      (∫⁻ x, H x ∂μ) = c * ∫⁻ x : I → ℝ, H (toLp 2 x) * f x := by
    rw [hMeasure, lintegral_withDensity_eq_lintegral_mul _ hF hH]
    change (∫⁻ x : EuclideanSpace ℝ I, (c * f x.ofLp) * H x) = _
    have hEq (x : EuclideanSpace ℝ I) :
        c * f x.ofLp * H x = c * (H (toLp 2 x.ofLp) * f x.ofLp) := by
      rw [WithLp.toLp_ofLp]
      ac_rfl
    simp_rw [hEq]
    rw [lintegral_const_mul' _ _ hFin]
    congr 1
    exact hMP.lintegral_comp ((hH.comp (PiLp.volume_preserving_toLp I).measurable).mul hf)
  have h1 : c*Z = 1 := by
    have h := hRead (fun _ ↦ 1) measurable_const
    have : IsProbabilityMeasure μ := by unfold μ; infer_instance
    simpa only [lintegral_one, measure_univ, one_mul, Z] using h.symm
  change J = (∫⁻ x, G x ∂μ) * Z
  rw [hRead G hG]
  change J = c * J * Z
  rw [mul_comm c J, mul_assoc J c Z, h1, mul_one]



/-- A small scalar reduction in precision has an exponential
volume cost linear in the dimension and in the relative reduction. -/
theorem lintegral_crossoverGaussianQuadratic_rescale_le {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {W t : ℝ} (hW : 0 < W)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    let Z (u : ℝ) := ∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp (-u * (x ⬝ᵥ A *ᵥ x)))
    Z ((1-t)*W) ≤ ENNReal.ofReal (Real.exp ((Fintype.card I : ℝ)*t)) * Z W := by
  intro Z
  have h₁ : 0 < 1 - t := by linarith only [ht']
  have h₂ : (1-t)⁻¹ - 1 ≤ 2*t := by
    rw [← one_div, sub_le_iff_le_add, div_le_iff₀ h₁]
    nlinarith only [mul_nonneg ht (show 0 ≤ 1-2*t by linarith only [ht'])]
  have hlog := (Real.log_le_sub_one_of_pos (inv_pos.mpr h₁)).trans h₂
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (inv_pos.mpr h₁), two_mul, Real.exp_add, ← pow_two] at h
  have hRoot : (Real.sqrt (1-t))⁻¹ ≤ Real.exp t := by
    apply (sq_le_sq₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le).mp
    rwa [inv_pow, Real.sq_sqrt h₁.le]
  have hVol (u : ℝ) (hu : 0 < u) :
      Z u = ENNReal.ofReal ((Real.sqrt A.det)⁻¹ * (Real.sqrt (Real.pi/u))^Fintype.card I) := by
    have hGauss := lintegral_exp_neg_gaussianQuadratic hA (W := 2*u) (mul_pos (by norm_num) hu)
    rw [show 2*Real.pi/(2*u) = Real.pi/u by ring] at hGauss
    rw [← hGauss]
    apply lintegral_congr
    intro x
    congr 2
    ring
  have hScale : Real.sqrt (Real.pi/((1-t)*W)) ≤ Real.exp t * Real.sqrt (Real.pi/W) := by
    rw [show Real.pi/((1-t)*W) = (1-t)⁻¹ * (Real.pi/W) by field_simp,
      Real.sqrt_mul (inv_nonneg.mpr h₁.le), Real.sqrt_inv]
    exact mul_le_mul_of_nonneg_right hRoot (Real.sqrt_nonneg _)
  rw [hVol _ (mul_pos h₁ hW), hVol W hW, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hScale _) (by positivity)).trans_eq ?_
  rw [mul_pow, Real.exp_nat_mul]
  ring

end NHBandPoisson
