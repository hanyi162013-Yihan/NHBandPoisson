module

public import NHBandPoisson.ExtremePoissonLaplace
public import NHBandPoisson.ExponentialMaximumGumbel

/-! The centered rate-one exponential sample converges as a point
process to the Poisson process of intensity exp(-x) dx. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal CompactlySupported Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

def centeredExponentialCoordinateProcess (W : ℕ) (x : Fin W → ℝ) : ExtremeCoordinateProcess :=
  finite (FiniteBorelObservation.ofAtoms (Finset.univ : Finset (Fin W)) (fun j ↦ x j - Real.log W))

theorem continuous_centeredExponentialCoordinateProcess (W : ℕ) :
    Continuous (centeredExponentialCoordinateProcess W) :=
  (continuous_finite_ofAtoms _).comp (continuous_pi fun j ↦ (continuous_apply j).sub continuous_const)

def centeredExponentialCoordinateProcessLaw (W : ℕ) : ProbabilityMeasure ExtremeCoordinateProcess :=
  observationLaw (unitExpSample W) (continuous_centeredExponentialCoordinateProcess W).measurable

theorem integral_shifted_unitExp_laplaceDeficit {W : ℕ} (hW : 0 < W)
    (f : CompactLaplaceTest ℝ) {a : ℝ} (hSupport : ∀ t < a, f.val t = 0)
    (hShift : 0 ≤ a + Real.log W) :
    (∫ x : ℝ, 1 - Real.exp (-f.val (x - Real.log W)) ∂expMeasure 1) =
      (∫ y : ℝ, (1 - Real.exp (-f.val y)) * Real.exp (-y)) / W := by
  let H (t : ℝ) := 1 - Real.exp (-f.val t)
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hPDF : Measurable (exponentialPDF 1) := ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have hTop : ∀ᵐ x : ℝ ∂volume, exponentialPDF 1 x < ⊤ := ae_of_all _ fun x ↦ by
    rw [exponentialPDF_eq]
    exact ENNReal.ofReal_lt_top
  change (∫ x, H (x - Real.log W) ∂(volume : Measure ℝ).withDensity (exponentialPDF 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hPDF hTop]
  have hDrop : (fun x : ℝ ↦ (exponentialPDF 1 x).toReal • H (x - Real.log W)) =
      fun x ↦ H (x - Real.log W) * Real.exp (-x) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
      simp only [one_mul]
    · have hZero : f.val (x - Real.log W) = 0 := hSupport _ (by linarith)
      simp [H, hZero, exponentialPDF_of_neg (lt_of_not_ge hx)]
  rw [hDrop]
  let G (y : ℝ) := H y * Real.exp (-(y + Real.log W))
  have hTrans : (∫ x : ℝ, H (x - Real.log W) * Real.exp (-x)) = ∫ y : ℝ, G y := by
    calc
      _ = ∫ x : ℝ, G (x + -Real.log W) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x ↦ by simp [G, sub_eq_add_neg, add_assoc]
      _ = _ := integral_add_right_eq_self (μ := (volume : Measure ℝ)) G (-Real.log W)
  rw [hTrans]
  have hScale : G = fun y ↦ (H y * Real.exp (-y)) / W := by
    funext y
    have hExp : Real.exp (-(y + Real.log W)) = Real.exp (-y) / W := by
      rw [neg_add_rev, Real.exp_add, Real.exp_neg (Real.log (W : ℝ)), Real.exp_log hW', div_eq_mul_inv, mul_comm]
    change H y * Real.exp (-(y + Real.log W)) = _
    rw [hExp, mul_div_assoc]
  rw [hScale, integral_div]

theorem integral_centeredExponentialCoordinateProcess_laplace {W : ℕ} (hW : 0 < W)
    (f : CompactLaplaceTest ℝ) {a : ℝ} (hSupport : ∀ t < a, f.val t = 0)
    (hShift : 0 ≤ a + Real.log W) :
    (∫ p, (laplace p f : ℝ) ∂(centeredExponentialCoordinateProcessLaw W : Measure ExtremeCoordinateProcess)) =
      (1 - (∫ y : ℝ, (1 - Real.exp (-f.val y)) * Real.exp (-y)) / W) ^ W := by
  have hLap : Continuous (fun p : ExtremeCoordinateProcess ↦ (laplace p f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  change (∫ p, (laplace p f : ℝ) ∂(unitExpSample W).map (centeredExponentialCoordinateProcess W)) = _
  rw [integral_map (continuous_centeredExponentialCoordinateProcess W).measurable.aemeasurable hLap.aestronglyMeasurable]
  let H (y : ℝ) := Real.exp (-f.val (y - Real.log W))
  have hEq (x : Fin W → ℝ) : (laplace (centeredExponentialCoordinateProcess W x) f : ℝ) = ∏ j : Fin W, H (x j) := by
    change Real.exp (-testIntegral f.val (centeredExponentialCoordinateProcess W x)) = _
    rw [centeredExponentialCoordinateProcess, testIntegral_finite_ofAtoms, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [hEq]
  change (∫ x : Fin W → ℝ, ∏ j, H (x j) ∂Measure.pi (fun _ : Fin W ↦ expMeasure 1)) = _
  rw [integral_fintype_prod_eq_prod (f := fun _ : Fin W ↦ H)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hH : Continuous H :=
    (f.val.continuous.comp (continuous_id.sub continuous_const)).neg.rexp
  have hI : Integrable H (expMeasure 1) := by
    apply Integrable.of_bound hH.aestronglyMeasurable 1
    exact ae_of_all _ fun y ↦ by
      change ‖Real.exp (-f.val (y - Real.log W))‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property _))
  have h := integral_shifted_unitExp_laplaceDeficit hW f hSupport hShift
  change (∫ x, ((fun _ : ℝ ↦ (1 : ℝ)) x - H x) ∂expMeasure 1) = _ at h
  rw [integral_sub (integrable_const 1) hI, integral_const] at h
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  linarith

theorem tendsto_centeredExponentialCoordinateProcessLaw :
    Tendsto centeredExponentialCoordinateProcessLaw atTop (𝓝 extremeCoordinatePoissonLaw) := by
  apply LocallyFiniteBorelObservation.tendsto_of_laplace extremeCoordinatePoissonLaw_innerRegular
  intro f
  rw [integral_extremeCoordinatePoissonLaw_laplace]
  obtain ⟨a, b, hBounds⟩ := exists_bounds_on_realCompactTest f.val
  have hSupport : ∀ t < a, f.val t = 0 := fun t ht ↦ not_not.mp (fun h ↦ ht.not_ge (hBounds t h).1)
  let T := ∫ y : ℝ, (1 - Real.exp (-f.val y)) * Real.exp (-y)
  change Tendsto _ atTop (𝓝 (Real.exp (-T)))
  have hLog : Tendsto (fun W : ℕ ↦ Real.log (W : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (Real.tendsto_one_add_div_pow_exp (-T)).congr'
  filter_upwards [eventually_ge_atTop 1, hLog.eventually_ge_atTop (-a)] with W hW hA
  have hShift : 0 ≤ a + Real.log W := by linarith
  rw [integral_centeredExponentialCoordinateProcess_laplace hW f hSupport hShift]
  change (1 + -T / (W : ℝ)) ^ W = (1 - T / (W : ℝ)) ^ W
  rw [neg_div, sub_eq_add_neg]

end NHBandPoisson
