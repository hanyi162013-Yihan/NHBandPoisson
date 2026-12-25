module

public import NHBandPoisson.SquareMomentComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The linear phase error controls the absolute multiplier error.
Taking the real part makes the phase contribution quadratic. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

def ginibreComplexAngularMultiplier (u θ : ℝ) : ℂ := Complex.exp ((u:ℂ)+Complex.I*(θ:ℂ))

theorem norm_ginibreComplexAngularMultiplier_sub_one_le (u θ : ℝ) :
    ‖ginibreComplexAngularMultiplier u θ-1‖ ≤ |Real.exp u-1|+|θ| := by
  let A : ℂ := Real.exp u
  let B := Complex.exp (Complex.I*(θ:ℂ))
  have hE : ginibreComplexAngularMultiplier u θ = A*B := by
    simp only [ginibreComplexAngularMultiplier,Complex.exp_add,A,B,Complex.ofReal_exp]
  have hEq : A*B-1=(A-1)*B+(B-1) := by ring
  rw [hE,hEq]
  calc
    _ ≤ ‖(A-1)*B‖+‖B-1‖ := norm_add_le _ _
    _ = |Real.exp u-1|+‖B-1‖ := by
      rw [norm_mul,show ‖B‖=1 from Complex.norm_exp_I_mul_ofReal θ,mul_one]
      simp only [A,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ _ := add_le_add_right
      (by simpa only [B,Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ)) _

theorem abs_re_ginibreComplexAngularMultiplier_sub_one_le (u θ : ℝ) :
    |(ginibreComplexAngularMultiplier u θ).re-1| ≤ |Real.exp u-1|+θ^2/2 := by
  have hC := Real.cos_two_mul_eq_one_sub (x:=θ/2)
  rw [show 2*(θ/2)=θ by ring] at hC
  have hCos : 1-Real.cos θ ≤ θ^2/2 := by
    rw [hC]
    nlinarith only [Real.sin_sq_le_sq (x:=θ/2)]
  have hRe : (ginibreComplexAngularMultiplier u θ).re = Real.exp u*Real.cos θ := by
    unfold ginibreComplexAngularMultiplier
    rw [Complex.exp_add,← Complex.ofReal_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]
  rw [hRe,show Real.exp u*Real.cos θ-1=(Real.exp u-1)*Real.cos θ+(Real.cos θ-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one θ))]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ))
    (by linarith only [hCos])

theorem ginibreComplexAngularMultiplier_integral_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (u θ : Ω → ℝ) (hu : AEStronglyMeasurable u μ) (hθ : MemLp θ 2 μ)
    (hReal : Integrable (fun x ↦ |Real.exp (u x)-1|) μ) :
    let F (x : Ω) := ginibreComplexAngularMultiplier (u x) (θ x)
    Integrable F μ ∧
    (∫ x, ‖F x-1‖ ∂μ) ≤ (∫ x, |Real.exp (u x)-1| ∂μ)+Real.sqrt (∫ x, (θ x)^2 ∂μ) ∧
    (∫ x, |(F x).re-1| ∂μ) ≤ (∫ x, |Real.exp (u x)-1| ∂μ)+(∫ x, (θ x)^2 ∂μ)/2 := by
  intro F
  have hF : AEStronglyMeasurable F μ :=
    Complex.continuous_exp.comp_aestronglyMeasurable
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hu).add
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hθ.aestronglyMeasurable).const_mul Complex.I))
  have hAbs : Integrable (fun x ↦ |θ x|) μ := by
    simpa only [Real.norm_eq_abs] using (hθ.integrable (by norm_num)).norm
  have hFSub : Integrable (fun x ↦ F x-1) μ :=
    (hReal.add hAbs).mono' (hF.sub aestronglyMeasurable_const)
      (ae_of_all _ fun x ↦ norm_ginibreComplexAngularMultiplier_sub_one_le (u x) (θ x))
  have hΘsq := (memLp_two_iff_integrable_sq hθ.aestronglyMeasurable).mp hθ
  have hRf : AEStronglyMeasurable (fun x ↦ (F x).re-1) μ :=
    (Complex.continuous_re.comp_aestronglyMeasurable hF).sub aestronglyMeasurable_const
  have hRsub : Integrable (fun x ↦ (F x).re-1) μ :=
    (hReal.add (hΘsq.div_const 2)).mono' hRf
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact
        abs_re_ginibreComplexAngularMultiplier_sub_one_le (u x) (θ x))
  have hInt := hFSub.add (integrable_const (1:ℂ) (μ:=μ))
  have he : (fun x ↦ F x-1)+(fun _ ↦ (1:ℂ)) = F := by funext x; simp
  rw [he] at hInt
  refine ⟨hInt,?_,?_⟩
  · calc
      _ ≤ ∫ x, |Real.exp (u x)-1|+|θ x| ∂μ :=
        integral_mono hFSub.norm (hReal.add hAbs)
          (fun x ↦ norm_ginibreComplexAngularMultiplier_sub_one_le (u x) (θ x))
      _ ≤ _ := by
        rw [integral_add hReal hAbs]
        exact add_le_add_right (integral_abs_le_sqrt_integral_sq hθ) _
  · calc
      _ ≤ ∫ x, |Real.exp (u x)-1|+(θ x)^2/2 ∂μ :=
        integral_mono (by simpa only [Real.norm_eq_abs] using hRsub.norm)
          (hReal.add (hΘsq.div_const 2))
          (fun x ↦ abs_re_ginibreComplexAngularMultiplier_sub_one_le (u x) (θ x))
      _ = _ := by rw [integral_add hReal (hΘsq.div_const 2),integral_div]

theorem ginibreComplexAngularMultiplier_mean_reality
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {F : Ω → ℂ} (hF : Integrable F μ)
    (hConj : ∀ x, F (T x) = star (F x)) :
    (∫ x, F x ∂μ).im = 0 := by
  let G (x : Ω) := (F x).im
  have hG : Integrable G μ := Complex.imCLM.integrable_comp hF
  have hComp : (∫ x, G x ∂μ) = ∫ x, G (T x) ∂μ := by
    nth_rw 1 [← hT.map_eq]
    exact integral_map hT.aemeasurable (hT.map_eq.symm ▸ hG.aestronglyMeasurable)
  have he : (fun x ↦ G (T x)) = fun x ↦ -G x := by
    funext x
    change (F (T x)).im = -(F x).im
    rw [hConj]
    rfl
  rw [he,integral_neg] at hComp
  have hI := integral_im hF
  change (∫ x, G x ∂μ)=(∫ x, F x ∂μ).im at hI
  linarith

theorem norm_integral_ginibreComplexAngularMultiplier_sub_one_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (u θ : Ω → ℝ) (hu : AEStronglyMeasurable u μ) (hθ : MemLp θ 2 μ)
    (hReal : Integrable (fun x ↦ |Real.exp (u x)-1|) μ) :
    let F (x : Ω) := ginibreComplexAngularMultiplier (u x) (θ x)
    (∫ x, F x ∂μ).im = 0 →
      ‖(∫ x, F x ∂μ)-1‖ ≤ (∫ x, |Real.exp (u x)-1| ∂μ)+(∫ x, (θ x)^2 ∂μ)/2 := by
  intro F hI
  obtain ⟨hF,_,hR⟩ := ginibreComplexAngularMultiplier_integral_bounds u θ hu hθ hReal
  have hIm : ((∫ x, F x ∂μ)-1).im = 0 := by rw [Complex.sub_im,Complex.one_im,sub_zero,hI]
  rw [← Complex.abs_re_eq_norm.mpr hIm,Complex.sub_re,Complex.one_re]
  have hRe := integral_re hF
  change (∫ x, (F x).re ∂μ) = (∫ x, F x ∂μ).re at hRe
  rw [← hRe]
  have hRint : Integrable (fun x ↦ (F x).re) μ := Complex.reCLM.integrable_comp hF
  calc
    _ = |∫ x, (F x).re-1 ∂μ| := by
      rw [integral_sub hRint (integrable_const 1)]
      simp
    _ ≤ _ := abs_integral_le_integral_abs.trans hR

end NHBandPoisson
