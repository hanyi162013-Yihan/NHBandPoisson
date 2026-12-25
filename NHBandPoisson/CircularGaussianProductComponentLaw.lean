module

public import NHBandPoisson.CircularGaussianProductAtomless
public import NHBandPoisson.GaussianUnitary
public import NHBandPoisson.GaussianRadial
public import NHBandPoisson.UnitExponentialLogRatio

/-! Each real component of the product of independent standard circular
Gaussians is half the difference of two independent unit exponentials. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace NHBandPoisson

def gaussianSumDifference (p : ℂ × ℂ) : ℂ × ℂ :=
  let c : ℂ := (Real.sqrt (1 / 2) : ℝ)
  (c * p.1 + c * p.2, c * p.1 - c * p.2)

theorem measurePreserving_gaussianSumDifference (σ : ℝ≥0) :
    MeasurePreserving gaussianSumDifference ((circularGaussian σ).prod (circularGaussian σ))
      ((circularGaussian σ).prod (circularGaussian σ)) := by
  let c : ℂ := (Real.sqrt (1 / 2) : ℝ)
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![c, c; c, -c]
  let μ := Measure.pi (fun _ : Fin 2 ↦ circularGaussian σ)
  let E := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℂ) ≃ᵐ ℂ × ℂ)
  have hE : MeasurePreserving E μ ((circularGaussian σ).prod (circularGaussian σ)) :=
    measurePreserving_finTwoArrow _
  have hc : conj c = c := Complex.conj_ofReal _
  have hcc : c * c = 1 / 2 := by
    rw [show c * c = ((Real.sqrt (1 / 2) * Real.sqrt (1 / 2) : ℝ) : ℂ) from
      (Complex.ofReal_mul _ _).symm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hA : A * Aᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Fin.sum_univ_two, Matrix.one_apply, hc, hcc]
  have hM : MeasurePreserving (fun x ↦ A *ᵥ x) μ μ :=
    ⟨(continuous_const.matrix_mulVec continuous_id).measurable, map_circularGaussian_pi_mulVec σ A hA⟩
  have hEq : gaussianSumDifference = E ∘ (fun x ↦ A *ᵥ x) ∘ E.symm := by
    funext p
    apply Prod.ext <;> simp [gaussianSumDifference, A, E, dotProduct,
      Fin.sum_univ_two, MeasurableEquiv.finTwoArrow, sub_eq_add_neg, c]
  rw [hEq]
  exact hE.comp (hM.comp hE.symm)

theorem re_mul_conj_eq_sumDifference (p : ℂ × ℂ) :
    (p.2 * conj p.1).re =
      (‖(gaussianSumDifference p).1‖ ^ 2 - ‖(gaussianSumDifference p).2‖ ^ 2) / 2 := by
  let c := Real.sqrt (1 / 2 : ℝ)
  have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  simp only [gaussianSumDifference, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.sub_re, Complex.mul_im,
    Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]
  change p.2.re * p.1.re - p.2.im * -p.1.im =
    ((c * p.1.re + c * p.2.re) * (c * p.1.re + c * p.2.re) +
      (c * p.1.im + c * p.2.im) * (c * p.1.im + c * p.2.im) -
      ((c * p.1.re - c * p.2.re) * (c * p.1.re - c * p.2.re) +
        (c * p.1.im - c * p.2.im) * (c * p.1.im - c * p.2.im))) / 2
  linear_combination -(2 * p.1.re * p.2.re + 2 * p.1.im * p.2.im) * hc

theorem normSq_gaussianSumDifference (p : ℂ × ℂ) :
    ‖(gaussianSumDifference p).1‖ ^ 2 + ‖(gaussianSumDifference p).2‖ ^ 2 =
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  let c := Real.sqrt (1 / 2 : ℝ)
  have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  simp only [gaussianSumDifference, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.add_re, Complex.sub_re, Complex.mul_im, Complex.add_im, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  change (c * p.1.re + c * p.2.re) * (c * p.1.re + c * p.2.re) +
    (c * p.1.im + c * p.2.im) * (c * p.1.im + c * p.2.im) +
    ((c * p.1.re - c * p.2.re) * (c * p.1.re - c * p.2.re) +
      (c * p.1.im - c * p.2.im) * (c * p.1.im - c * p.2.im)) =
      p.1.re * p.1.re + p.1.im * p.1.im + (p.2.re * p.2.re + p.2.im * p.2.im)
  linear_combination (2 * (p.1.re ^ 2 + p.1.im ^ 2 + p.2.re ^ 2 + p.2.im ^ 2)) * hc

theorem map_circularGaussian_prod_mul_conj_complexPart (imag : Bool) :
    ((circularGaussian (1 / 2)).prod (circularGaussian (1 / 2))).map
      (fun p : ℂ × ℂ ↦ complexPart imag (p.2 * conj p.1)) =
      ((expMeasure 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2) := by
  let μ := circularGaussian (1 / 2)
  let R (p : ℂ × ℂ) := (p.2 * conj p.1).re
  let F (z : ℂ) := ‖z‖ ^ 2
  let D (p : ℝ × ℝ) := (p.1 - p.2) / 2
  have hF : Measurable F := (continuous_norm.pow 2).measurable
  have hD : Measurable D := (continuous_fst.sub continuous_snd).div_const 2 |>.measurable
  have hM : μ.map F = expMeasure 1 := by
    simpa [μ, F] using circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)
  have hParts : (μ.prod μ).map (fun p : ℂ × ℂ ↦ complexPart imag (p.2 * conj p.1)) =
      (μ.prod μ).map R := by
    cases imag
    · rfl
    · let U (z : ℂ) := z * (-Complex.I)
      let T : ℂ × ℂ → ℂ × ℂ := Prod.map id U
      have hU : Measurable U := (continuous_id.mul continuous_const).measurable
      have hT : Measurable T := measurable_id.prodMap hU
      have hMap : (μ.prod μ).map T = μ.prod μ := by
        change (μ.prod μ).map (Prod.map id U) = μ.prod μ
        rw [← Measure.map_prod_map μ μ measurable_id hU, Measure.map_id]
        have hI : ‖-Complex.I‖₊ = 1 := by
          apply NNReal.eq
          simp
        rw [show μ.map U = μ by
          simpa [μ, U, hI] using circularGaussian_map_mul_const (1 / 2) (-Complex.I)]
      have hR : Measurable R := Complex.continuous_re.measurable.comp
        (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst)).measurable
      have hEq : (fun p : ℂ × ℂ ↦ complexPart true (p.2 * conj p.1)) = R ∘ T := by
        funext p
        change (p.2 * conj p.1).im = ((p.2 * -Complex.I) * conj p.1).re
        rw [mul_right_comm p.2]
        simp [Complex.mul_re]
      rw [hEq, ← Measure.map_map hR hT, hMap]
  change (μ.prod μ).map _ = ((expMeasure 1).prod (expMeasure 1)).map D
  rw [hParts, ← hM, Measure.map_prod_map _ _ hF hF, Measure.map_map hD (hF.prodMap hF)]
  have hEq : R = (D ∘ Prod.map F F) ∘ gaussianSumDifference := funext re_mul_conj_eq_sumDifference
  rw [hEq, ← Measure.map_map (hD.comp (hF.prodMap hF))
      (measurePreserving_gaussianSumDifference (1 / 2)).measurable,
    (measurePreserving_gaussianSumDifference (1 / 2)).map_eq]

theorem measure_unitExpProd_halfDifference_tail {t : ℝ} (ht : 0 ≤ t) :
    ((expMeasure 1).prod (expMeasure 1)) {p : ℝ × ℝ | t < (p.1 - p.2) / 2} =
      ENNReal.ofReal (Real.exp (-(2 * t)) / 2) := by
  let μ := expMeasure 1
  let E := {p : ℝ × ℝ | t < (p.1 - p.2) / 2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((measurable_fst.sub measurable_snd).div_const 2)
  have hSlice (y : ℝ) : (fun x : ℝ ↦ (x, y)) ⁻¹' E = Ioi (2 * t + y) := by
    ext x
    change t < (x - y) / 2 ↔ 2 * t + y < x
    constructor <;> intro h <;> linarith
  have hSliceLaw : (fun y : ℝ ↦ μ (Ioi (2 * t + y))) =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (Real.exp (-(2 * t)) * Real.exp (-y)) := by
    filter_upwards [ae_unitExp_nonneg] with y hy
    rw [← ofReal_measureReal (measure_ne_top _ _), real_unitExp_Ioi (by positivity)]
    congr 1
    rw [neg_add, Real.exp_add]
  have hIntegrable : Integrable (fun y : ℝ ↦ Real.exp (-(2 * t)) * Real.exp (-y)) μ := by
    simpa using (integrable_unitExp_exp_neg_mul (by norm_num : (0 : ℝ) ≤ 1)).const_mul (Real.exp (-(2 * t)))
  have hMean : (∫ y : ℝ, Real.exp (-y) ∂μ) = 1 / 2 := by
    convert integral_unitExp_exp_neg_mul (by norm_num : (0 : ℝ) ≤ 1) using 1 <;> norm_num [μ]
  change μ.prod μ E = _
  rw [Measure.prod_apply_symm hE]
  simp_rw [hSlice]
  rw [lintegral_congr_ae hSliceLaw, ← ofReal_integral_eq_lintegral_ofReal hIntegrable
    (ae_of_all _ fun _ ↦ by positivity), integral_const_mul, hMean]
  congr 1
  ring

theorem measure_circularGaussian_prod_mul_conj_complexPart_tail (imag : Bool) {t : ℝ} (ht : 0 ≤ t) :
    ((circularGaussian (1 / 2)).prod (circularGaussian (1 / 2)))
      {p : ℂ × ℂ | t < complexPart imag (p.2 * conj p.1)} =
      ENNReal.ofReal (Real.exp (-(2 * t)) / 2) := by
  have hF : Measurable (fun p : ℂ × ℂ ↦ complexPart imag (p.2 * conj p.1)) :=
    (continuous_complexPart imag).measurable.comp
      (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst)).measurable
  have hD : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2) :=
    (measurable_fst.sub measurable_snd).div_const 2
  change ((circularGaussian (1 / 2)).prod (circularGaussian (1 / 2)))
    ((fun p : ℂ × ℂ ↦ complexPart imag (p.2 * conj p.1)) ⁻¹' Ioi t) = _
  rw [← Measure.map_apply hF measurableSet_Ioi,
    map_circularGaussian_prod_mul_conj_complexPart imag, Measure.map_apply hD measurableSet_Ioi]
  exact measure_unitExpProd_halfDifference_tail ht

theorem real_unitExpProd_halfDifference_tail (t : ℝ) :
    ((expMeasure 1).prod (expMeasure 1)).real {p : ℝ × ℝ | t < (p.1 - p.2) / 2} =
      if 0 ≤ t then Real.exp (-(2 * t)) / 2 else 1 - Real.exp (2 * t) / 2 := by
  let μ := (expMeasure 1).prod (expMeasure 1)
  let D (p : ℝ × ℝ) := (p.1 - p.2) / 2
  have hD : Measurable D := (measurable_fst.sub measurable_snd).div_const 2
  have hTail (t : ℝ) (ht : 0 ≤ t) : μ.real {p | t < D p} = Real.exp (-(2 * t)) / 2 := by
    change (μ {p | t < D p}).toReal = _
    rw [measure_unitExpProd_halfDifference_tail ht, ENNReal.toReal_ofReal (by positivity)]
  by_cases ht : 0 ≤ t
  · simpa only [ite_eq_left ht] using hTail t ht
  have hSet : MeasurableSet {p | t < D p} := measurableSet_lt measurable_const hD
  have hNe : ∀ᵐ p ∂μ, D p ≠ t := by
    have hM : MeasurableSet {p | D p ≠ t} := (hD (measurableSet_singleton t)).compl
    apply (Measure.ae_prod_iff_ae_ae hM).mpr
    apply ae_of_all
    intro x
    have hVol : ∀ᵐ y : ℝ ∂volume, y ≠ x - 2 * t := by rw [ae_iff]; simp
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hVol] with y hy he
    apply hy
    change (x - y) / 2 = t at he
    linarith
  have hSplit : {p | t < D p}ᶜ =ᵐ[μ] {p | -t < D p.swap} := by
    filter_upwards [hNe] with p hp
    apply propext
    change ¬ t < (p.1 - p.2) / 2 ↔ -t < (p.2 - p.1) / 2
    have hp' : (p.1 - p.2) / 2 ≠ t := hp
    constructor
    · intro h
      have hLt := lt_of_le_of_ne (not_lt.mp h) hp'
      linarith
    · intro h h'
      linarith
  have hSym : μ.real {p | -t < D p.swap} = μ.real {p | -t < D p} := by
    have hM : MeasurableSet {p | -t < D p} := measurableSet_lt measurable_const hD
    change (μ (Prod.swap ⁻¹' {p | -t < D p})).toReal = (μ {p | -t < D p}).toReal
    rw [← Measure.map_apply measurable_swap hM, Measure.prod_swap]
  have h : μ.real {p | t < D p}ᶜ = Real.exp (2 * t) / 2 := by
    rw [measureReal_congr hSplit, hSym, hTail (-t) (by linarith)]
    ring_nf
  rw [measureReal_compl hSet, probReal_univ] at h
  change μ.real {p | t < D p} = _
  rw [ite_eq_right ht]
  linarith

theorem real_circularGaussian_prod_mul_conj_complexPart_tail (imag : Bool) (t : ℝ) :
    ((circularGaussian (1 / 2)).prod (circularGaussian (1 / 2))).real
      {p : ℂ × ℂ | t < complexPart imag (p.2 * conj p.1)} =
      if 0 ≤ t then Real.exp (-(2 * t)) / 2 else 1 - Real.exp (2 * t) / 2 := by
  have hF : Measurable (fun p : ℂ × ℂ ↦ complexPart imag (p.2 * conj p.1)) :=
    (continuous_complexPart imag).measurable.comp
      (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst)).measurable
  have hD : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2) :=
    (measurable_fst.sub measurable_snd).div_const 2
  change (((circularGaussian (1 / 2)).prod (circularGaussian (1 / 2)))
    ((fun p : ℂ × ℂ ↦ complexPart imag (p.2 * conj p.1)) ⁻¹' Ioi t)).toReal = _
  rw [← Measure.map_apply hF measurableSet_Ioi,
    map_circularGaussian_prod_mul_conj_complexPart imag, Measure.map_apply hD measurableSet_Ioi]
  exact real_unitExpProd_halfDifference_tail t

end NHBandPoisson
