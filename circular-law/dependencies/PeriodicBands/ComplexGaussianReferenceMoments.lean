module

public import PeriodicBands.StandardGaussianRealEntry
public import EllipticLaw.Appendix.CircularGaussianLaw
public import EllipticLaw.Appendix.GaussianCharacterization
public import EllipticLaw.Appendix.ComplexSecondMoments

/-! # A real-plus-circular Gaussian mixture with exact complex second moments -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def complexGaussianRawMeasure : Measure (ℝ × Coordinates 2) :=
  standardGaussianRealEntryLaw.law.prod circularGaussianLaw

instance complexGaussianRawMeasure_probability : IsProbabilityMeasure complexGaussianRawMeasure := by
  unfold complexGaussianRawMeasure
  infer_instance

instance complexGaussianRawMeasure_isGaussian : IsGaussian complexGaussianRawMeasure := by
  change IsGaussian ((gaussianReal 0 1).prod (gaussianCoordinateLaw 2 (1 / 2)))
  infer_instance

def complexGaussianMixture (a b : ℂ) : (ℝ × Coordinates 2) →ₗ[ℝ] ℂ where
  toFun q := a * (q.1 : ℂ) + b * circularGaussianLabel q.2
  map_add' q r := by
    change a * ((q.1 + r.1 : ℝ) : ℂ) + b * circularGaussianLabel (q.2 + r.2) = _
    rw [Complex.ofReal_add, map_add]
    ring
  map_smul' t q := by
    change a * ((t * q.1 : ℝ) : ℂ) + b * circularGaussianLabel (t • q.2) =
      (t : ℂ) * (a * (q.1 : ℂ) + b * circularGaussianLabel q.2)
    rw [Complex.ofReal_mul, map_smul]
    simp only [Complex.real_smul, RingHom.id_apply]
    ring

theorem complex_gaussian_mixture_memLp (a b : ℂ) :
    MemLp (complexGaussianMixture a b) 2 complexGaussianRawMeasure := by
  have hf : MemLp (fun q : ℝ × Coordinates 2 => a * (q.1 : ℂ)) 2 complexGaussianRawMeasure :=
    (standardGaussianRealEntryLaw.memLp.ofReal.comp_fst circularGaussianLaw).const_mul a
  have hg : MemLp (fun q : ℝ × Coordinates 2 => b * circularGaussianLabel q.2) 2 complexGaussianRawMeasure :=
    (circularGaussianLabel_memLp_two.comp_snd standardGaussianRealEntryLaw.law).const_mul b
  exact hf.add hg

theorem complex_gaussian_mixture_mean (a b : ℂ) :
    (∫ q, complexGaussianMixture a b q ∂complexGaussianRawMeasure) = 0 := by
  have hf : MemLp (fun q : ℝ × Coordinates 2 => a * (q.1 : ℂ)) 2 complexGaussianRawMeasure :=
    (standardGaussianRealEntryLaw.memLp.ofReal.comp_fst circularGaussianLaw).const_mul a
  have hg : MemLp (fun q : ℝ × Coordinates 2 => b * circularGaussianLabel q.2) 2 complexGaussianRawMeasure :=
    (circularGaussianLabel_memLp_two.comp_snd standardGaussianRealEntryLaw.law).const_mul b
  change (∫ q : ℝ × Coordinates 2, a * (q.1 : ℂ) + b * circularGaussianLabel q.2
    ∂standardGaussianRealEntryLaw.law.prod circularGaussianLaw) = 0
  have hAdd := integral_add (hf.integrable (by norm_num)) (hg.integrable (by norm_num))
  dsimp only [complexGaussianRawMeasure] at hAdd
  rw [hAdd,
    integral_fun_fst (fun x : ℝ => a * (x : ℂ)),
    integral_fun_snd (fun x : Coordinates 2 => b * circularGaussianLabel x),
    probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_complex_ofReal,
    standardGaussianRealEntryLaw.centered, circularGaussianLabel_mean]
  simp

theorem complex_gaussian_mixture_cross_mean (a b : ℂ) :
    (∫ q : ℝ × Coordinates 2, (a * (q.1 : ℂ)) * conj (b * circularGaussianLabel q.2)
      ∂complexGaussianRawMeasure) = 0 := by
  have hFun (q : ℝ × Coordinates 2) : a * (q.1 : ℂ) * conj (b * circularGaussianLabel q.2) =
      (a * conj b) * ((q.1 : ℂ) * conj (circularGaussianLabel q.2)) := by rw [map_mul]; ring
  simp_rw [hFun]
  rw [integral_const_mul]
  change (a * conj b) * (∫ q : ℝ × Coordinates 2, (q.1 : ℂ) * conj (circularGaussianLabel q.2)
    ∂standardGaussianRealEntryLaw.law.prod circularGaussianLaw) = 0
  rw [integral_prod_mul (fun x : ℝ => (x : ℂ)) (fun x : Coordinates 2 => conj (circularGaussianLabel x)),
    integral_complex_ofReal, standardGaussianRealEntryLaw.centered]
  simp

theorem complex_gaussian_mixture_second_moment (a b : ℂ) :
    (∫ q, ‖complexGaussianMixture a b q‖ ^ 2 ∂complexGaussianRawMeasure) = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hf : MemLp (fun q : ℝ × Coordinates 2 => a * (q.1 : ℂ)) 2 complexGaussianRawMeasure :=
    (standardGaussianRealEntryLaw.memLp.ofReal.comp_fst circularGaussianLaw).const_mul a
  have hg : MemLp (fun q : ℝ × Coordinates 2 => b * circularGaussianLabel q.2) 2 complexGaussianRawMeasure :=
    (circularGaussianLabel_memLp_two.comp_snd standardGaussianRealEntryLaw.law).const_mul b
  have h := complex_secondMoment_add complexGaussianRawMeasure hf hg
  change (∫ q, ‖complexGaussianMixture a b q‖ ^ 2 ∂complexGaussianRawMeasure) = _ at h
  rw [h]
  have hCrossZero : (∫ q : ℝ × Coordinates 2, a * (q.1 : ℂ) * conj (b * circularGaussianLabel q.2)
      ∂complexGaussianRawMeasure) = 0 := complex_gaussian_mixture_cross_mean a b
  rw [hCrossZero, Complex.zero_re, mul_zero, add_zero]
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (∫ q : ℝ × Coordinates 2, ‖a‖ ^ 2 * q.1 ^ 2 ∂standardGaussianRealEntryLaw.law.prod circularGaussianLaw) +
    (∫ q : ℝ × Coordinates 2, ‖b‖ ^ 2 * ‖circularGaussianLabel q.2‖ ^ 2
      ∂standardGaussianRealEntryLaw.law.prod circularGaussianLaw) = _
  rw [integral_fun_fst (fun x : ℝ => ‖a‖ ^ 2 * x ^ 2),
    integral_fun_snd (fun x : Coordinates 2 => ‖b‖ ^ 2 * ‖circularGaussianLabel x‖ ^ 2),
    probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    standardGaussianRealEntryLaw.variance, circularGaussianLabel_secondMoment]
  simp only [probReal_univ, mul_one, one_smul]

theorem complex_gaussian_mixture_square_moment (a b : ℂ) :
    (∫ q, (complexGaussianMixture a b q) ^ 2 ∂complexGaussianRawMeasure) = a ^ 2 := by
  let f := fun q : ℝ × Coordinates 2 => a * (q.1 : ℂ)
  let g := fun q : ℝ × Coordinates 2 => b * circularGaussianLabel q.2
  have hf : MemLp f 2 complexGaussianRawMeasure :=
    (standardGaussianRealEntryLaw.memLp.ofReal.comp_fst circularGaussianLaw).const_mul a
  have hg : MemLp g 2 complexGaussianRawMeasure :=
    (circularGaussianLabel_memLp_two.comp_snd standardGaussianRealEntryLaw.law).const_mul b
  have hf₂ : Integrable (fun q => (f q) ^ 2) complexGaussianRawMeasure :=
    (hf.integrable_mul hf).congr (ae_of_all _ (fun q => (pow_two (f q)).symm))
  have hg₂ : Integrable (fun q => (g q) ^ 2) complexGaussianRawMeasure :=
    (hg.integrable_mul hg).congr (ae_of_all _ (fun q => (pow_two (g q)).symm))
  have hCross : Integrable (fun q => (2 : ℂ) * (f q * g q)) complexGaussianRawMeasure := by
    simpa only [Pi.mul_apply] using (hf.integrable_mul hg).const_mul (2 : ℂ)
  have hPoly (q : ℝ × Coordinates 2) : (complexGaussianMixture a b q) ^ 2 = (f q) ^ 2 + 2 * (f q * g q) + (g q) ^ 2 := by
    change (f q + g q) ^ 2 = _
    ring
  simp_rw [hPoly]
  have hAdd := integral_add (hf₂.add hCross) hg₂
  have hAdd' := integral_add hf₂ hCross
  simp only [Pi.add_apply] at hAdd hAdd'
  rw [hAdd, hAdd', integral_const_mul]
  have hF : (∫ q, (f q) ^ 2 ∂complexGaussianRawMeasure) = a ^ 2 := by
    simp only [f, mul_pow, ← Complex.ofReal_pow]
    rw [integral_const_mul]
    change a ^ 2 * (∫ q : ℝ × Coordinates 2, ((q.1 ^ 2 : ℝ) : ℂ)
      ∂standardGaussianRealEntryLaw.law.prod circularGaussianLaw) = _
    rw [integral_fun_fst (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)), probReal_univ, one_smul,
      integral_complex_ofReal, standardGaussianRealEntryLaw.variance]
    simp
  have hG : (∫ q, (g q) ^ 2 ∂complexGaussianRawMeasure) = 0 := by
    simp only [g, mul_pow]
    rw [integral_const_mul]
    change b ^ 2 * (∫ q : ℝ × Coordinates 2, (circularGaussianLabel q.2) ^ 2
      ∂standardGaussianRealEntryLaw.law.prod circularGaussianLaw) = _
    rw [integral_fun_snd (fun x : Coordinates 2 => (circularGaussianLabel x) ^ 2), probReal_univ,
      one_smul, circularGaussianLabel_square_mean, mul_zero]
  have hFG : (∫ q, f q * g q ∂complexGaussianRawMeasure) = 0 := by
    have hPoint (q : ℝ × Coordinates 2) : f q * g q = (a * b) * ((q.1 : ℂ) * circularGaussianLabel q.2) := by dsimp [f, g]; ring
    simp_rw [hPoint]
    rw [integral_const_mul]
    change (a * b) * (∫ q : ℝ × Coordinates 2, (q.1 : ℂ) * circularGaussianLabel q.2
      ∂standardGaussianRealEntryLaw.law.prod circularGaussianLaw) = 0
    rw [integral_prod_mul (fun x : ℝ => (x : ℂ)) circularGaussianLabel,
      integral_complex_ofReal, standardGaussianRealEntryLaw.centered]
    simp
  rw [hF, hG, hFG]
  ring

theorem complex_gaussian_mixture_map_isGaussian (a b : ℂ) :
    IsGaussian (Measure.map (complexGaussianMixture a b) complexGaussianRawMeasure) := by
  change IsGaussian (Measure.map (complexGaussianMixture a b).toContinuousLinearMap complexGaussianRawMeasure)
  infer_instance

end PeriodicBands
