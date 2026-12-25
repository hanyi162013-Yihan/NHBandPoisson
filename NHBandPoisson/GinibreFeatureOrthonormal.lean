module

public import NHBandPoisson.GinibreKernel
public import NHBandPoisson.SchurFlagVolumeFactor
public import NHBandPoisson.CircularGaussianMoments
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The Gaussian monomials are orthonormal for planar Lebesgue measure. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate Real

namespace NHBandPoisson

theorem continuous_ginibreFeature (i : ℕ) : Continuous (ginibreFeature i) := by
  have h : Continuous ginibreGaussianWeight :=
    (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)).div_const _
  exact (Complex.continuous_ofReal.comp (h.div_const _)).mul (continuous_id.pow _)

private theorem ginibreFeature_norm_sq (i : ℕ) (z : ℂ) :
    ‖ginibreFeature i z‖ ^ 2 = (Real.pi * (i.factorial : ℝ))⁻¹ *
      ((‖z‖^2)^i * Real.exp (-‖z‖^2)) := by
  have h : 0 ≤ ginibreGaussianWeight z / Real.sqrt (i.factorial : ℝ) := by
    unfold ginibreGaussianWeight
    positivity
  rw [ginibreFeature,norm_mul,Complex.norm_real,Real.norm_of_nonneg h,norm_pow,mul_pow,
    ginibreGaussianWeight,div_pow,div_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt (by positivity),
    ← Real.exp_nat_mul,← pow_mul,Nat.mul_comm i 2,pow_mul]
  have he : (2 : ℝ) * (-‖z‖ ^ 2 / 2) = -‖z‖^2 := by ring
  push_cast
  rw [he]
  ring

private theorem lintegral_ginibreRadial (i : ℕ) :
    (∫⁻ z : ℂ, ENNReal.ofReal ((‖z‖^2)^i * Real.exp (-‖z‖^2))) =
      ENNReal.ofReal (Real.pi * (i.factorial : ℝ)) := by
  let F (z : ℂ) := ENNReal.ofReal ((‖z‖^2)^i)
  let G (z : ℂ) := ENNReal.ofReal ((‖z‖^2)^i * Real.exp (-‖z‖^2))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (((continuous_norm.pow 2).pow i).measurable)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    (((continuous_norm.pow 2).pow i).mul (Real.continuous_exp.comp (continuous_norm.pow 2).neg)).measurable
  have he := unitCircularGaussian_norm_sq_moment i
  change (∫⁻ z, F z ∂circularGaussian (1/2)) = (i.factorial : ℝ≥0∞) at he
  rw [circularGaussian_eq_withDensity (by norm_num : (1/2 : ℝ≥0) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity _) hF,
    ← ENNReal.ofReal_natCast] at he
  have h : (fun z : ℂ ↦ circularGaussianDensity (1/2) z * F z) =
      fun z ↦ ENNReal.ofReal Real.pi⁻¹ * G z := by
    funext z
    rw [circularGaussianDensity_half,ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi⁻¹),mul_assoc]
    congr 1
    unfold G F
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm]
  change (∫⁻ z, circularGaussianDensity (1/2) z * F z) = _ at he
  rw [h,lintegral_const_mul _ hG] at he
  have hex : ENNReal.ofReal Real.pi * ENNReal.ofReal Real.pi⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul Real.pi_pos.le,mul_inv_cancel₀ Real.pi_pos.ne',ENNReal.ofReal_one]
  calc
    _ = ENNReal.ofReal Real.pi * (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, G z) := by
      rw [← mul_assoc,hex,one_mul]
    _ = _ := by rw [he,← ENNReal.ofReal_mul Real.pi_pos.le]

theorem lintegral_ginibreFeature_norm_sq (i : ℕ) :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖ginibreFeature i z‖ ^ 2)) = 1 := by
  simp_rw [ginibreFeature_norm_sq,ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.pi * (i.factorial : ℝ))⁻¹)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_ginibreRadial,
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem ginibreFeature_memLp_two (i : ℕ) : MemLp (ginibreFeature i) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_ginibreFeature i).aestronglyMeasurable).mpr
  refine ⟨((continuous_ginibreFeature i).norm.pow 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _)),
    lintegral_ginibreFeature_norm_sq]
  exact ENNReal.one_lt_top

theorem integrable_ginibreFeature_mul_conj (i j : ℕ) :
    Integrable (fun z ↦ ginibreFeature i z * conj (ginibreFeature j z)) := by
  have hJ : MemLp (fun z ↦ conj (ginibreFeature j z)) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_conj.comp (continuous_ginibreFeature j)).aestronglyMeasurable).mpr
    change Integrable (fun x : ℂ ↦ ‖conj (ginibreFeature j x)‖^2) volume
    simp only [Complex.norm_conj]
    exact (memLp_two_iff_integrable_sq_norm (continuous_ginibreFeature j).aestronglyMeasurable).mp
      (ginibreFeature_memLp_two j)
  exact (ginibreFeature_memLp_two i).integrable_mul hJ

private theorem ginibreFeature_rotation (j : ℕ) (a : Circle) (z : ℂ) :
    ginibreFeature j (rotation a z) = (a : ℂ)^j * ginibreFeature j z := by
  have ha : ‖(a : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  rw [rotation_apply]
  unfold ginibreFeature ginibreGaussianWeight
  rw [norm_mul,ha,one_mul,mul_pow]
  ring

private theorem integral_ginibreFeature_mul_conj_of_lt {i j : ℕ} (hij : i < j) :
    (∫ z, ginibreFeature i z * conj (ginibreFeature j z)) = 0 := by
  let d := j-i
  have hd : d ≠ 0 := Nat.sub_ne_zero_of_lt hij
  let θ : ℝ := Real.pi / d
  let a := Circle.exp θ
  have hpow : (a : ℂ)^d = -1 := by
    rw [Circle.coe_exp,← Complex.exp_nat_mul]
    have he : (d : ℂ) * ((θ : ℂ) * Complex.I) = Real.pi * Complex.I := by
      unfold θ
      push_cast
      field_simp [show (d : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hd]
    rw [he,Complex.exp_pi_mul_I]
  have hji : j = i+d := by omega
  have ha : (a : ℂ) * conj (a : ℂ) = 1 := by
    rw [Complex.mul_conj',← Complex.ofReal_pow,Circle.norm_coe]
    norm_num
  have hPhase : (a : ℂ)^i * conj ((a : ℂ)^j) = -1 := by
    rw [hji,pow_add,hpow,mul_neg_one,map_neg,map_pow,mul_neg,← mul_pow,ha,one_pow]
  let F (z : ℂ) := ginibreFeature i z * conj (ginibreFeature j z)
  have hF : AEStronglyMeasurable F volume :=
    (integrable_ginibreFeature_mul_conj i j).aestronglyMeasurable
  have hRot (z : ℂ) : F (rotation a z) = -F z := by
    unfold F
    simp only [ginibreFeature_rotation,map_mul]
    calc
      _ = ((a : ℂ)^i * conj ((a : ℂ)^j)) * (ginibreFeature i z * conj (ginibreFeature j z)) := by ring
      _ = _ := by rw [hPhase,neg_one_mul]
  have hInt := (rotation a).measurePreserving.integral_comp (rotation a).toHomeomorph.measurableEmbedding F
  change (∫ z, F (rotation a z)) = ∫ z, F z at hInt
  simp_rw [hRot] at hInt
  rw [integral_neg] at hInt
  have h : (2 : ℂ) * (∫ z, F z) = 0 := by linear_combination -hInt
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem integral_ginibreFeature_mul_conj (i j : ℕ) :
    (∫ z, ginibreFeature i z * conj (ginibreFeature j z)) = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right (ne_of_lt h),integral_ginibreFeature_mul_conj_of_lt h]
  · rw [ite_eq_left rfl]
    have h : (∫ z : ℂ, ‖ginibreFeature i z‖ ^ 2) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))
        ((continuous_ginibreFeature i).norm.pow 2).aestronglyMeasurable,lintegral_ginibreFeature_norm_sq,
        ENNReal.toReal_one]
    simp_rw [Complex.mul_conj',← Complex.ofReal_pow]
    calc
      _ = Complex.ofReal (∫ z : ℂ, (‖ginibreFeature i z‖^2 : ℝ)) :=
        integral_ofReal (𝕜 := ℂ) (f := fun z : ℂ ↦ (‖ginibreFeature i z‖^2 : ℝ))
      _ = _ := by rw [h,Complex.ofReal_one]
  · rw [ite_eq_right (ne_of_gt h)]
    have hI := integral_ginibreFeature_mul_conj_of_lt h
    have hc := congrArg (fun z : ℂ ↦ conj z) hI
    rw [← integral_conj] at hc
    simpa only [map_mul,Complex.conj_conj,map_zero,mul_comm] using hc

end NHBandPoisson
